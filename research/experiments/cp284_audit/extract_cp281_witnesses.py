"""Extract cp281's original graph and LP witnesses without editing the submission."""

from contextlib import redirect_stdout
from io import StringIO
import json
from pathlib import Path
import runpy
import sys


GRID = ((32, 52), (40, 65), (37, 60), (35, 57), (27, 44), (38, 62),
        (30, 49), (33, 54), (22, 36), (36, 59), (25, 41), (14, 23))


def sparse(rows):
    return [[[j, str(value)] for j, value in enumerate(row) if value] for row in rows]


def extract():
    base = Path('research/experiments/cp281').resolve()
    sys.path.insert(0, str(base))
    submitted = runpy.run_path(str(base / 'verify_cp281.py'))
    farkas = sys.modules['farkas_and_threshold']
    frames = {}
    names = {'float_simplex_basis', 'solve_restricted_96_59',
             'verify_23_14_control', 'verify_96_59_explicit_simple_graph'}

    def capture(frame, event, result):
        if event == 'call' and frame.f_code.co_name in names:
            if Path(frame.f_code.co_filename).resolve().parent == base:
                frame.f_trace_lines = False
                return capture
        if event == 'return':
            frames[frame.f_code.co_name] = frame.f_locals.copy(), result
        return None

    def lp_witness(d, w, high_states, high_rows, low_keys, low_types):
        env, (status, primal, info) = frames['float_simplex_basis']
        columns = ([['H', *pair] for pair in high_states]
                   + [['A', h, *[low_keys[i] for i in (i1, i2, i3)]]
                      for h, i1, i2, i3, _ in high_rows]
                   + [['B', q, *outs] for q, outs in low_types])
        witness = {
            'grid': [d, w], 'status': status, 'columns': columns,
            'equations': sparse(env['A_eq']), 'upper_bounds': sparse(env['A_le']),
            'eq_rhs': list(map(str, env['b_eq'])), 'le_rhs': list(map(str, env['b_le'])),
            'objective': list(map(str, env['c_obj'])),
        }
        if status == 'infeasible':
            w_eq, w_le, rhs = info
            witness.update(farkas_eq=list(map(str, w_eq)), farkas_le=list(map(str, w_le)),
                           farkas_rhs=str(rhs))
        else:
            value, claimed_dual_ok = info
            std_dual = [0] * (env['m_eq'] + env['m_le'])
            assert env['y_opt'] is not None
            for i, y in zip(env['indep_rows'], env['y_opt'], strict=True):
                std_dual[i] = -env['row_signs'][i] * y
            witness.update(primal=list(map(str, primal)), value=str(value),
                           upper_dual=list(map(str, std_dual)), claimed_dual_ok=claimed_dual_ok)
        return witness

    sys.settrace(capture)
    try:
        submitted['verify_96_59_explicit_simple_graph']()
        env96, _ = frames['verify_96_59_explicit_simple_graph']
        submitted['verify_23_14_control']()
        env23, _ = frames['verify_23_14_control']
        submitted['solve_restricted_96_59']([59, 61, 64, 72])
        env_lp, _ = frames['solve_restricted_96_59']
        witnesses = [lp_witness(59, 96, env_lp['high_states'], env_lp['high_row_types'],
                                env_lp['q_degs'], env_lp['low_types'])]
        with redirect_stdout(StringIO()):
            for d, w in GRID:
                _, _, _, types = farkas.build_and_solve(d, w)
                witnesses.append(lp_witness(d, w, *types))
    finally:
        sys.settrace(None)

    graph96 = (env96['high_meta'], env96['low_wt'], env96['H_to_L'], env96['L_to_H'])
    high23 = [(w, r, env23['high_mod4'][i])
              for i, (w, r) in enumerate((w, r) for _, w, r, n, _ in env23['high_roles']
                                         for _ in range(n))]
    lows23 = [w for _, w, n, _ in env23['low_roles'] for _ in range(n)]
    graph23 = (high23, lows23, env23['H_to_L'], env23['L_to_H'])
    return {'graphs': {'96/59': graph96, '23/14': graph23}, 'lp_witnesses': witnesses}


if __name__ == '__main__':
    result = extract()
    with Path(sys.argv[1]).open('x', encoding='utf-8', newline='\n') as stream:
        json.dump(result, stream, separators=(',', ':'))
        stream.write('\n')
    print(f"Extracted {len(result['graphs'])} graphs and {len(result['lp_witnesses'])} LP witnesses.")
