# Cp256. Correction to the time count in cp255

The last inequality of the nonsurplus display in [cp255 Section 2](../cp255/SPLIT_RANK.md) is unsupported. Its middle bound equals
\[
 \tfrac32 B_t+\tfrac54 R_t-Z_t/20=\tfrac65 Z_t-B_t/16.
\]
The old script checked the coefficient of \(R_t\) only. Preserve \(R_t,Z_t\) and the surplus test \(R_t-B_{t+1}\ge Z_t/25\) exactly as stated there. The following proof replaces the time summation and recovers the claimed theorem including its constants.

Let \(c=49/40,\ P_t=R_t+cB_t\). As before \(W_t\le P_t\le2W_t\). On a good window (1) of cp255 gives \(R_{t+1}\ge 3B_t/2,\ B_{t+1}\ge R_t/4\). On a nonsurplus good window use the stronger \(B_{t+1}>R_t-Z_t/25\). Thus
\[
 P_{t+1}\ge \frac{24c}{25}R_t+
     \left(\frac32-\frac{c}{20}\right)B_t\ge\frac{117}{100}P_t,
\]
since \(24c/25=147/125\) and \(3/(2c)-1/20=1151/980>117/100\). On a surplus good window \(P_{t+1}\ge (c/4)P_t\), as \(3/2\ge c^2/4\). On any other step with exponents in \(\{2,4\}\), \(P_{t+1}\ge P_t/8\) by counting output copies. The exact inequality
\[
                    (117/100)^8(49/160)>1
\]
now gives the result. Indeed, with \(s\) surplus and \(b\) bad steps among \(N\), write \(u=\log(117/100),\ v=\log(160/49)\). Then
\[
 (N-b)u-(u+v)s-b\log 8\le\log(P_N/P_0)
 \le \log(2 L_N/\log 2).
\]
Here \(8u>v\) and \(b=O_Y(1+L_N)\) by the same fixed-prime charge, with the finitely many boundary dates counted separately. This gives \(s\ge N/9-O_Y(1+L_N)\).

For the extension to other exponents add the count of other bases to \(P_t\) as in cp255 Section 5. Since \(49Z_t/50\le P_t\le Z_t\), the positive logarithmic loss on an exceptional step increases by at most \(\log(50/49)\). This fits the stated exceptional-step hypothesis. Sections 3 and 4 of cp255 use the original \(Z_t\) and require no new coefficient estimates. The claim concerns rank before pulling back through future transfers. It gives no additivity across dates.

Solo paper correction, independent review pending. Exact checks are in [routes.py](../../experiments/cp256/routes.py).
