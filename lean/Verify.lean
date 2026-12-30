import PtolemaicFanoObstructions

/-!
# Axiom Audit (`Verify.lean`)

Prints `#print axioms` on every exported theorem in `PtolemaicFanoObstructions` to confirm
`0 sorry`, `0 native_decide` (`Lean.ofReduceBool` / `Lean.trustCompiler` absent), and standard
Lean 4 kernel axioms only.
-/

#print axioms PtolemaicFanoObstructions.cross_block_margin_det_identity
#print axioms PtolemaicFanoObstructions.cross_block_ptolemy_margin_transport
#print axioms PtolemaicFanoObstructions.ptolemaic_abs_cross_diff_le
#print axioms PtolemaicFanoObstructions.j73_tripod_symmetry_breaking_chain
#print axioms PtolemaicFanoObstructions.j73_s7_proxy_below_fano_apex
#print axioms PtolemaicFanoObstructions.j73_s7_star_ptolemy_upper_bound
#print axioms PtolemaicFanoObstructions.j73_fano_apex_15_slice_ceiling
#print axioms PtolemaicFanoObstructions.j73_pair_cliques_partition_210_edges
#print axioms PtolemaicFanoObstructions.j73_degree1_k5_cop_identity
#print axioms PtolemaicFanoObstructions.j73_kernel_triangle_slack
#print axioms PtolemaicFanoObstructions.j73_kernel_all_k5_cop_zero
#print axioms PtolemaicFanoObstructions.j73_kernel_metric_properties
#print axioms PtolemaicFanoObstructions.f7_leg_sum_identities
#print axioms PtolemaicFanoObstructions.f7_tripod_sos_homogeneous
#print axioms PtolemaicFanoObstructions.f7_tripod_sos_simplex
#print axioms PtolemaicFanoObstructions.f7_quotient_pseudometric_and_ptolemaic
#print axioms PtolemaicFanoObstructions.f7_combinatorics_checked
#print axioms PtolemaicFanoObstructions.f7_canonical_tripod_admissible_and_attains
#print axioms PtolemaicFanoObstructions.f7_kkt_quotient_uniqueness
