/-
Copyright (c) 2026 Ivan Bešević (Independent Researcher, ORCID: 0009-0004-4124-1465).
All rights reserved.

check_axioms.lean — Zero-Trust Axiom Audit for ALL 4 Pillars of `ssr-k3-lower-bounds-v5`.
Every theorem MUST depend strictly on `[propext, Classical.choice, Quot.sound]`
(or zero axioms for pure `by rfl` tree/table certificates).
-/

import SSRV5

-- Pillar 1: Exact `⌈max Φ₃⌉ = 5980` & Sharp Norm-Method Bounds
#print axioms SSRV5.phi3_cert_tree_5980_ok
#print axioms SSRV5.phi3_1d_bernstein_16_ok
#print axioms SSRV5.phi3_1d_bernstein_32_ok
#print axioms SSRV5.phi3_mono_2d_bern_ok
#print axioms SSRV5.phi3_exact_global_le_597995_100
#print axioms SSRV5.phi3_exact_global_le_5980
#print axioms SSRV5.phi3_exact_integer_ceiling
#print axioms SSRV5.r_k3_sharp_5980
#print axioms SSRV5.r_k3_even_parity_sharp_5980

-- Pillar 2: Exact `⌈max Φ_{4,2}⌉ = 305` & `(4,2) ↔ (3,3)` Duality
#print axioms SSRV5.phi42_cert_treeA_305_ok
#print axioms SSRV5.phi42_cert_treeB_305_ok
#print axioms SSRV5.phi42_1d_bernstein_4_ok
#print axioms SSRV5.phi42_mono_2d_bern_ok
#print axioms SSRV5.phi42_duality_phi3
#print axioms SSRV5.phi42_exact_global_le_305
#print axioms SSRV5.phi42_exact_integer_ceiling

-- Pillar 3: Exact Unbounded-Span PTE-6 (`14400 ≤ |Δe₆|`) & Uniform `k = 6` Narrow Window
#print axioms SSRV5.k6_p2_even
#print axioms SSRV5.k6_p3_dvd_6
#print axioms SSRV5.k6_p4_dvd_48
#print axioms SSRV5.k6_p5_dvd_360
#print axioms SSRV5.pte6_e6_dvd_3600
#print axioms SSRV5.pte6_min_gap_14400
#print axioms SSRV5.pte6_minimal_witness
#print axioms SSRV5.rpow_k6_pte_two_sided
#print axioms SSRV5.rpow_k6_upper_sharp
#print axioms SSRV5.rpow_k6_narrow_window_exact
#print axioms SSRV5.rpow_k6_narrow_window_L3_exact
#print axioms SSRV5.rth_root_k6_narrow_window_exact
#print axioms SSRV5.k6_narrow_sqrt_exact
#print axioms SSRV5.k6_narrow_cbrt_exact

-- Pillar 4: 6th-Moment Parseval Global Bounds (`Φ₄..Φ₇`) & Algebraic Collapse Barriers (`Φ₆, Φ₇`)
#print axioms SSRV5.Parseval6Certs.checkLnTab256_ok
#print axioms SSRV5.phi4_parseval6_le
#print axioms SSRV5.phi5_parseval6_le
#print axioms SSRV5.phi6_parseval6_le
#print axioms SSRV5.phi7_parseval6_le
#print axioms SSRV5.phi6_collapsed_exact
#print axioms SSRV5.phi6_extremal_barrier
#print axioms SSRV5.phi7_collapsed_exact
#print axioms SSRV5.phi7_extremal_barrier

-- Master Summary Suite
#print axioms SSRV5.ssr_v5_master_suite
