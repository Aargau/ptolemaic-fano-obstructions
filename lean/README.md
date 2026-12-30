# Zero-Import Lean 4 Formalization (`PtolemaicFanoObstructions`)

Zero-import Lean 4 (`leanprover/lean4:v4.37.1` over `Init` only; `0` external dependencies, `0 sorry`, `0 native_decide`) formalization of the algebraic and finite-combinatorial core theorems for the Padded Fano graph $F_7$, the $t = 7$ $K_4$-decomposed obstructions, and the exceptional Johnson graph $J(7,3)$.

## Modules and Exported Theorems

1. **`PtolemaicFanoObstructions.Basic`**
   - `IsPseudometric`, `IsPtolemaic`, `IsMassAdmissible`, `IsAdmissible` over `Rat`.
   - `cross_block_margin_det_identity` & `cross_block_ptolemy_margin_transport`: Universal Stage-1 cross-block 4-point Ptolemy margin transport inequality
     $$\bigl|d_{A,i}^{(B)}\, d_{A,k}^{(C)} - d_{A,k}^{(B)}\, d_{A,i}^{(C)}\bigr| \le \bar{d}_{BC}\, d(i, k)$$
     for arbitrary finite block sizes and probability weights $p_B \in \Delta_{|B|}, p_C \in \Delta_{|C|}$.

2. **`PtolemaicFanoObstructions.Johnson73`**
   - `j73_tripod_symmetry_breaking_chain`: Exact evaluation and strict chain $\omega(81, 45, 39) = \frac{100489}{780} < \frac{648}{5} = \omega(90, 36, 36) < \frac{525}{4}$.
   - `j73_s7_proxy_below_fano_apex` & `j73_s7_star_ptolemy_upper_bound`: Exact rational polynomial proof from 4-point Ptolemy $d_1^2 \le 2 d_2^2$ on $(\{0,1,6\},\{0,2,6\},\{0,3,4\},\{3,4,6\})$ and the 15-vertex star capacity inequality $16 d_1 + 12 d_2 \le 15$ checking $P(\frac{128648715}{1000000}) > 0 > P(\frac{128648716}{1000000})$ and proving $F(d) = 210 d_1 < \frac{128648716}{1000000} < \frac{100489}{780} < \frac{648}{5}$.
   - `j73_fano_apex_15_slice_ceiling`: Exhaustive 15-slice capacity verification $\omega(\min(81, 42 + 3k), 3k, 84 - 3k) \le \frac{100489}{780}$ for all $k \in \{0, \dots, 14\}$.
   - `j73_pair_cliques_partition_210_edges` & `j73_degree1_k5_cop_identity`: Kernel-verified $12$-regularity and partition of the 210 edges of $J(7,3)$ on $\binom{[7]}{3}$ (`Fin 35`) into 21 edge-disjoint $K_5$ pair-cliques and exact symbolic degree-1 identity $F(d) = \frac{525}{4} - \frac{25}{4}\sum_{q=0}^{20} \mathrm{cop}(K_5^{(q)})(d)$.
   - `j73_kernel_triangle_slack` & `j73_kernel_metric_properties`: Exact properties of the negative-type Bose–Mesner kernel metric $d_0 = (\frac{5}{8}, \frac{5}{12}, \frac{5}{8})$ ($F(d_0) = \frac{525}{4}$, $\mathrm{cop}(K_5^{(q)})(d_0) = 0$ for all 21 cliques, `IsPseudometric 35`, non-degenerate triangle slack $\ge \frac{5}{24}$ attained at $((0,1,2),(0,1,3),(0,4,5))$, and 4-point Ptolemy defect $-\frac{25}{576}$ on $((0,1,2),(0,1,3),(0,4,5),(0,4,6))$).

3. **`PtolemaicFanoObstructions.PaddedFanoF7`**
   - `f7_tripod_sos_homogeneous` & `f7_tripod_sos_simplex`: Exact 3-square sum-of-squares copositivity identity $4(a^* \Lambda_A \Lambda_B + b^* \Lambda_A \Lambda_C + c^* \Lambda_B \Lambda_C) = 1 - 4\sum_X \alpha_X(\Lambda_X - \lambda_X^*)^2 \le 1$.
   - `f7_combinatorics_checked` & `f7_canonical_tripod_admissible_and_attains`: Kernel-verified 42-edge `F_7` structure with cross-edges `(14, 13, 8)`, full `IsAdmissible 14 f7CanonicalTripod`, and $F(d^{(1)}) = \frac{39601}{1456}$.
   - `f7_kkt_quotient_uniqueness`: Quotient bound $14 a + 13 b + 8 c \le \frac{39601}{1456}$, $3 \times 3$ KKT system of absolute determinant $2 \cdot 91 \cdot 56 \cdot 52 = 529984 \ne 0$, and unique solution $(a^*, b^*, c^*) = (\frac{18905}{20384}, \frac{17313}{18928}, \frac{3383}{11648})$.

4. **`Verify`**
   - Runs `#print axioms` across all 19 exported theorems.

## Build & Verify

```powershell
cd lean
lake build
```
