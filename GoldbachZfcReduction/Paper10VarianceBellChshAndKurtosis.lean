import GoldbachZfcReduction.Paper10PolarizationAndBonferroni

open scoped BigOperators

/-
Module 2 (`Paper10VarianceBellChshAndKurtosis.lean`):
Standalone pure-ZFC formalization of Theorems 1.3 and 1.4 of Paper 10:
- Theorem 1.3: Window spin variance-flip Cauchy-Schwarz duality `(M_2 - 2 * F_bar)^2 ≤ M_2 * V_K`
  (forcing `V_K > (9 / 25) * M_2 = 36%` whenever `F_bar < (1 / 5) * M_2` or `F_bar > (4 / 5) * M_2`,
  and `> 35 / 99 > 7 / 20` off-diagonal pair correlation at `K ≥ 100`), 4-point variance cap
  symmetric half-flip pinch forcing `P_{--} > (1 / 5) * M_2 = 20%` double-negative collision without
  two-point Chowla, bounded-spin Paley-Zygmund concentration (`V_K > (9 / 25) * M_2` and unit cap `1`
  at spin threshold `|s_K| ≥ 2 / 5` forcing `M_res > (5 / 21) * M_2 > (238 / 1000) * M_2`), and
  fourth-moment kurtosis chain `(M_2 - 2 * F_bar)^4 ≤ M_2^3 * K_4` forcing `K_4 > (81 / 625) * M_2`.
- Theorem 1.4: Four-shift closed-loop even-flip topological invariant
  `(1 - s_0 * s_1) + (1 - s_1 * s_2) + (1 - s_2 * s_3) + (1 - s_3 * s_0) ∈ {0, 2, 4} * 2` (single
  parity flip forces a compensating flip), universal commutative-ring Arithmetic Bell-CHSH Constant
  Norm Identity `(s_0 * t_0 + s_0 * t_1 + s_1 * t_0 - s_1 * t_1)^2 = 4` (and cyclic 4-spin variant
  `(s_1 * s_2 + s_2 * s_3 + s_3 * s_4 - s_4 * s_1)^2 = 4`) whenever unit spins satisfy `s_i^2 = t_j^2 = 1`,
  weighted rough-measure constant CHSH energy `∑ w_i * B_i^2 = 4 * M_2`, and bistate `±2` symmetric
  frustration pinch.
-/

namespace GoldbachZfcReduction

-- ============================================================================
-- Theorem 1.3: Window Spin Variance-Flip Duality, Paley-Zygmund & Kurtosis
-- ============================================================================

/--
Theorem 1.3(a): Pointwise spin-flip linear and squared identities: for any unit base spin `s0^2 = 1`
and window flip fraction `fK = (1 - s0 * sK) / 2`, `1 - 2 * fK = s0 * sK` and `(1 - 2 * fK)^2 = sK^2`.
-/
theorem paper10_thm1_3_pointwise_spin_flip_linear_and_squared_identities
    (s0 sK fK : ℝ) (hs0 : s0 ^ 2 = 1) (hfK : fK = (1 - s0 * sK) / 2) :
    (1 - 2 * fK = s0 * sK) ∧ ((1 - 2 * fK) ^ 2 = sK ^ 2) := by
  have hlin : 1 - 2 * fK = s0 * sK := by linarith
  refine ⟨hlin, ?_⟩
  calc (1 - 2 * fK) ^ 2 = (s0 * sK) ^ 2 := by rw [hlin]
    _ = s0 ^ 2 * sK ^ 2 := by ring
    _ = 1 * sK ^ 2 := by rw [hs0]
    _ = sK ^ 2 := by ring

/--
Theorem 1.3(b): Square-root-free weighted window `L^2` spin variance-flip Cauchy-Schwarz duality
`(M_2 - 2 * F_bar)^2 ≤ M_2 * V_K` over any `Finset`.
-/
theorem paper10_thm1_3_weighted_window_spin_variance_flip_duality
    {ι : Type*} (S : Finset ι) (w s0 sK fK : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hs0 : ∀ i ∈ S, (s0 i) ^ 2 = 1)
    (hfK : ∀ i ∈ S, fK i = (1 - s0 i * sK i) / 2) :
    ((∑ i ∈ S, w i) - 2 * (∑ i ∈ S, w i * fK i)) ^ 2 ≤
      (∑ i ∈ S, w i) * (∑ i ∈ S, w i * (sK i) ^ 2) := by
  let g : ι → ℝ := fun i => 1 - 2 * fK i
  have hcs := (paper10_thm1_2_weighted_support_second_moment_convexity S w g hw).2
  have hlhs :
      (∑ i ∈ S, w i) - 2 * (∑ i ∈ S, w i * fK i) = ∑ i ∈ S, w i * g i := by
    calc (∑ i ∈ S, w i) - 2 * (∑ i ∈ S, w i * fK i)
        = (∑ i ∈ S, w i) - (∑ i ∈ S, 2 * (w i * fK i)) := by rw [← Finset.mul_sum]
      _ = ∑ i ∈ S, (w i - 2 * (w i * fK i)) := by rw [← Finset.sum_sub_distrib]
      _ = ∑ i ∈ S, w i * g i := Finset.sum_congr rfl (fun _ _ => by dsimp only [g]; ring)
  have hrhs :
      ∑ i ∈ S, w i * (g i) ^ 2 = ∑ i ∈ S, w i * (sK i) ^ 2 := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    dsimp only [g]
    rw [(paper10_thm1_3_pointwise_spin_flip_linear_and_squared_identities
          (s0 i) (sK i) (fK i) (hs0 i hi) (hfK i hi)).2]
  rw [hlhs, ← hrhs]
  exact hcs

/--
Theorem 1.3(c): Persistent-spin (`F_bar < (1 / 5) * M_2`) or anti-parity-flip (`F_bar > (4 / 5) * M_2`)
deviation forces `V_K > (9 / 25) * M_2 = 36%`, and via `K_r * (K_r - 1) * C_pair = K_r^2 * V_K - K_r * M_2`
forces off-diagonal pair correlation `C_pair > (35 / 99) * M_2 > (7 / 20) * M_2` for `K_r ≥ 100`.
-/
theorem paper10_thm1_3_low_or_high_flip_forces_nine_twentyfifths_variance_and_pair_persistence
    (M2 F_bar V_K K_r C_pair : ℝ)
    (hM2 : 0 < M2)
    (hflip : F_bar < (1 / 5) * M2 ∨ (4 / 5) * M2 < F_bar)
    (hdual : (M2 - 2 * F_bar) ^ 2 ≤ M2 * V_K) :
    ((9 / 25) * M2 < V_K) ∧
    (K_r ^ 2 * V_K = K_r * M2 + K_r * (K_r - 1) * C_pair →
      (K_r - 1) * (K_r * C_pair) = K_r * (K_r * V_K - M2)) ∧
    (100 ≤ K_r → (K_r - 1) * C_pair = K_r * V_K - M2 →
      (35 / 99) * M2 < C_pair ∧ (7 / 20) * M2 < C_pair) := by
  have hsq : ((3 / 5) * M2) ^ 2 < (M2 - 2 * F_bar) ^ 2 := by
    have hpos : 0 ≤ (3 / 5) * M2 := by linarith
    rcases hflip with hlo | hhi
    · have hd : (3 / 5) * M2 < M2 - 2 * F_bar := by linarith
      have hm := mul_lt_mul'' hd hd hpos hpos
      have hl : ((3 / 5) * M2) * ((3 / 5) * M2) = ((3 / 5) * M2) ^ 2 := by ring
      have hr : (M2 - 2 * F_bar) * (M2 - 2 * F_bar) = (M2 - 2 * F_bar) ^ 2 := by ring
      linarith
    · have hd : (3 / 5) * M2 < 2 * F_bar - M2 := by linarith
      have hm := mul_lt_mul'' hd hd hpos hpos
      have hl : ((3 / 5) * M2) * ((3 / 5) * M2) = ((3 / 5) * M2) ^ 2 := by ring
      have hr : (2 * F_bar - M2) * (2 * F_bar - M2) = (M2 - 2 * F_bar) ^ 2 := by ring
      linarith
  have hv : (9 / 25) * M2 < V_K := by
    have hl9 : ((3 / 5) * M2) ^ 2 = M2 * ((9 / 25) * M2) := by ring
    have hmv : M2 * ((9 / 25) * M2) < M2 * V_K := by linarith
    exact lt_of_mul_lt_mul_left hmv (le_of_lt hM2)
  refine ⟨hv, fun h => by linarith, fun hK hpair => ?_⟩
  have hKv : K_r * ((9 / 25) * M2) < K_r * V_K := mul_lt_mul_of_pos_left hv (by linarith)
  have h35 : ((9 / 25) * K_r - 1) * M2 - (35 / 99) * (K_r - 1) * M2 =
      ((16 / 2475) * (K_r - 100)) * M2 := by ring
  have hgap : 0 ≤ ((16 / 2475) * (K_r - 100)) * M2 :=
    mul_nonneg (by linarith) (le_of_lt hM2)
  have hltc : (K_r - 1) * ((35 / 99) * M2) < (K_r - 1) * C_pair := by linarith
  have hcp1 : (35 / 99) * M2 < C_pair := lt_of_mul_lt_mul_left hltc (by linarith)
  exact ⟨hcp1, by linarith⟩

/--
Theorem 1.3(d): Four-point variance cap `V_K ≤ eps^2 * M_2` symmetrically pinches mean flip density
around `M_2 / 2`: `((1 - eps) / 2) * M_2 ≤ F_bar ≤ ((1 + eps) / 2) * M_2`.
-/
theorem paper10_thm1_3_four_point_variance_cap_pinches_flip_around_half
    (M2 eps F_bar V_K : ℝ)
    (hM2 : 0 < M2) (heps : 0 ≤ eps)
    (hdual : (M2 - 2 * F_bar) ^ 2 ≤ M2 * V_K)
    (hcap : V_K ≤ eps ^ 2 * M2) :
    (((1 - eps) / 2) * M2 ≤ F_bar) ∧ (F_bar ≤ ((1 + eps) / 2) * M2) := by
  have hsq : (M2 - 2 * F_bar) ^ 2 ≤ (eps * M2) ^ 2 := by
    have hm : M2 * V_K ≤ M2 * (eps ^ 2 * M2) := mul_le_mul_of_nonneg_left hcap (le_of_lt hM2)
    have hr : M2 * (eps ^ 2 * M2) = (eps * M2) ^ 2 := by ring
    linarith
  have heM : 0 ≤ eps * M2 := mul_nonneg heps (le_of_lt hM2)
  have hdiff := sq_le_sq.mp hsq
  rw [abs_of_nonneg heM] at hdiff
  have hbounds := abs_le.mp hdiff
  exact ⟨by linarith, by linarith⟩

/--
Theorem 1.3(e): Four-point variance decay alone forces double-negative collision
`P_{--} > (3 / 10 - eps / 2) * M_2`, yielding `P_{--} > (1 / 5) * M_2 = 20%` at `eps ≤ 1 / 5`
(`V_K ≤ M_2 / 25`) without invoking two-point base-shift Chowla.
-/
theorem paper10_thm1_3_four_point_variance_decay_forces_one_fifth_double_negative
    (M2 eps P_mm P_mp P_pm F_bar : ℝ)
    (hM2 : 0 < M2)
    (hbase : (4 / 5) * M2 < P_mm + P_mp)
    (hpm : 0 ≤ P_pm)
    (hF : F_bar = P_mp + P_pm)
    (hpinch : F_bar ≤ ((1 + eps) / 2) * M2) :
    (((3 / 10) - eps / 2) * M2 < P_mm) ∧
    (eps ≤ 1 / 5 → F_bar ≤ (3 / 5) * M2 ∧ (1 / 5) * M2 < P_mm) := by
  refine ⟨by linarith, fun he15 => ?_⟩
  have heM : eps * M2 ≤ (1 / 5) * M2 := mul_le_mul_of_nonneg_right he15 (le_of_lt hM2)
  exact ⟨by linarith, by linarith⟩

/--
Theorem 1.3(f): Bounded-spin Paley-Zygmund `Finset` variance split (unit cap `s_K^2 ≤ 1` on the
resonance locus and `s_K^2 ≤ theta` on its complement) and lower bound `V_K - theta * M_2 ≤ (1 - theta) * M_res`.
-/
theorem paper10_thm1_3_paley_zygmund_bounded_spin_resonance_split
    {ι : Type*} (S : Finset ι) (w sK ind : ι → ℝ) (M2 M_res M_low V_K theta : ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hpt : ∀ i ∈ S, (sK i) ^ 2 ≤ 1 * ind i + theta * (1 - ind i)) :
    (∑ i ∈ S, w i * (sK i) ^ 2 ≤
      (∑ i ∈ S, w i * ind i) + theta * ((∑ i ∈ S, w i) - (∑ i ∈ S, w i * ind i))) ∧
    (M2 = M_res + M_low → V_K ≤ M_res + theta * M_low →
      V_K - theta * M2 ≤ (1 - theta) * M_res) := by
  have h1 := (paper10_thm1_2_reverse_markov_finset_partition_and_star_lower_bound
    S w (fun i => (sK i) ^ 2) ind 1 theta 1 theta 0 0 0 0 hw hpt).1
  refine ⟨by linarith, fun hM2 hub => ?_⟩
  rw [hM2]
  linarith

/--
Theorem 1.3(g): Bounded-spin Paley-Zygmund concentration at threshold `|s_K| ≥ 2 / 5` (`theta = 4 / 25`,
cap `1`): `V_K > (9 / 25) * M_2` forces high-correlation resonance core `M_res > (5 / 21) * M_2 > (238 / 1000) * M_2`
(`> 23.8%`).
-/
theorem paper10_thm1_3_paley_zygmund_five_twentyfirsts_resonance_core
    (M2 V_K M_res : ℝ)
    (_hM2 : 0 < M2)
    (hv : (9 / 25) * M2 < V_K)
    (hpz : V_K - (4 / 25) * M2 ≤ (21 / 25) * M_res) :
    ((5 / 21) * M2 < M_res) ∧ ((238 / 1000) * M2 < M_res) := by
  have h521 : (5 / 21) * M2 < M_res := by linarith
  exact ⟨h521, by linarith⟩

/--
Theorem 1.3(h): Weighted window fourth-moment kurtosis convexity `V_K^2 ≤ M_2 * K_4` and
`V_K > (9 / 25) * M_2 → K_4 > (81 / 625) * M_2 = 12.96%`.
-/
theorem paper10_thm1_3_weighted_fourth_moment_kurtosis_convexity
    {ι : Type*} (S : Finset ι) (w sK : ι → ℝ) (M2 V_K K_4 : ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) :
    ((∑ i ∈ S, w i * (sK i) ^ 2) ^ 2 ≤
      (∑ i ∈ S, w i) * (∑ i ∈ S, w i * (sK i) ^ 4)) ∧
    (0 < M2 → (9 / 25) * M2 < V_K → V_K ^ 2 ≤ M2 * K_4 → (81 / 625) * M2 < K_4) := by
  refine ⟨?_, ?_⟩
  · have hcs := (paper10_thm1_2_weighted_support_second_moment_convexity
      S w (fun i => (sK i) ^ 2) hw).2
    have hrhs : ∑ i ∈ S, w i * ((sK i) ^ 2) ^ 2 = ∑ i ∈ S, w i * (sK i) ^ 4 :=
      Finset.sum_congr rfl (fun _ _ => by ring)
    rw [hrhs] at hcs
    exact hcs
  · intro hM2 hv hk
    have hpos : 0 ≤ (9 / 25) * M2 := by linarith
    have hsq0 := mul_lt_mul'' hv hv hpos hpos
    have hl81 : ((9 / 25) * M2) * ((9 / 25) * M2) = M2 * ((81 / 625) * M2) := by ring
    have hrvk : V_K * V_K = V_K ^ 2 := by ring
    have hmk : M2 * ((81 / 625) * M2) < M2 * K_4 := by linarith
    exact lt_of_mul_lt_mul_left hmk (le_of_lt hM2)

/--
Theorem 1.3(i): Fourth-power kurtosis-flip chain inequality `(M_2 - 2 * F_bar)^4 ≤ M_2^3 * K_4`,
direct deduction `K_4 > (81 / 625) * M_2` when `F_bar < (1 / 5) * M_2` or `F_bar > (4 / 5) * M_2`,
and symmetric fourth-moment kurtosis pinch `(M_2 - 2 * F_bar)^4 ≤ eps4 * M_2^4` under `K_4 ≤ eps4 * M_2`.
-/
theorem paper10_thm1_3_fourth_moment_kurtosis_flip_chain_and_pinch
    (M2 F_bar V_K K_4 eps4 : ℝ)
    (hM2 : 0 ≤ M2) (hVK : 0 ≤ V_K)
    (h1 : (M2 - 2 * F_bar) ^ 2 ≤ M2 * V_K)
    (h2 : V_K ^ 2 ≤ M2 * K_4) :
    ((M2 - 2 * F_bar) ^ 4 ≤ M2 ^ 3 * K_4) ∧
    (0 < M2 → (F_bar < (1 / 5) * M2 ∨ (4 / 5) * M2 < F_bar) → (81 / 625) * M2 < K_4) ∧
    (K_4 ≤ eps4 * M2 → (M2 - 2 * F_bar) ^ 4 ≤ eps4 * M2 ^ 4) := by
  have hlhs_nn : 0 ≤ (M2 - 2 * F_bar) ^ 2 := sq_nonneg _
  have hrhs_nn : 0 ≤ M2 * V_K := mul_nonneg hM2 hVK
  have hsq1 := mul_le_mul h1 h1 hlhs_nn hrhs_nn
  have hl4 : (M2 - 2 * F_bar) ^ 2 * (M2 - 2 * F_bar) ^ 2 = (M2 - 2 * F_bar) ^ 4 := by ring
  have hr4 : (M2 * V_K) * (M2 * V_K) = M2 ^ 2 * V_K ^ 2 := by ring
  have hmul2 : M2 ^ 2 * V_K ^ 2 ≤ M2 ^ 2 * (M2 * K_4) :=
    mul_le_mul_of_nonneg_left h2 (sq_nonneg M2)
  have hr3 : M2 ^ 2 * (M2 * K_4) = M2 ^ 3 * K_4 := by ring
  have hchain : (M2 - 2 * F_bar) ^ 4 ≤ M2 ^ 3 * K_4 := by linarith
  refine ⟨hchain, ?_, ?_⟩
  · intro hM2_pos hflip
    have hv := (paper10_thm1_3_low_or_high_flip_forces_nine_twentyfifths_variance_and_pair_persistence
      M2 F_bar V_K 0 0 hM2_pos hflip h1).1
    have hpos : 0 ≤ (9 / 25) * M2 := by linarith
    have hsq0 := mul_lt_mul'' hv hv hpos hpos
    have hl81 : ((9 / 25) * M2) * ((9 / 25) * M2) = M2 * ((81 / 625) * M2) := by ring
    have hrvk : V_K * V_K = V_K ^ 2 := by ring
    have hmk : M2 * ((81 / 625) * M2) < M2 * K_4 := by linarith
    exact lt_of_mul_lt_mul_left hmk (le_of_lt hM2_pos)
  · intro hcap
    have hmul3 : M2 ^ 3 * K_4 ≤ M2 ^ 3 * (eps4 * M2) :=
      mul_le_mul_of_nonneg_left hcap (pow_nonneg hM2 3)
    have hrp : M2 ^ 3 * (eps4 * M2) = eps4 * M2 ^ 4 := by ring
    linarith

-- ============================================================================
-- Theorem 1.4: Four-Shift Even-Flip Loop & Arithmetic Bell-CHSH Norm Identity
-- ============================================================================

/--
Theorem 1.4(a): Four-shift closed-loop unit product and even-flip topological invariant: whenever
`s0^2 = s1^2 = s2^2 = s3^2 = 1`, `U_loop := (1 - s0*s1) + (1 - s1*s2) + (1 - s2*s3) + (1 - s3*s0)`
takes values exclusively in `{0 * 2, 2 * 2, 4 * 2}`, so `F_sq := U_loop / 2 ∈ {0, 2, 4}` satisfies
`F_sq * (F_sq - 2) * (F_sq - 4) = 0`.
-/
theorem paper10_thm1_4_four_spin_closed_loop_even_flip_invariant
    (s0 s1 s2 s3 : ℝ)
    (hs0 : s0 ^ 2 = 1) (hs1 : s1 ^ 2 = 1) (hs2 : s2 ^ 2 = 1) (hs3 : s3 ^ 2 = 1) :
    let U_loop := (1 - s0 * s1) + (1 - s1 * s2) + (1 - s2 * s3) + (1 - s3 * s0)
    let F_sq := U_loop / 2
    ((s0 * s1) * (s1 * s2) * (s2 * s3) * (s3 * s0) = 1) ∧
    (U_loop = 0 * 2 ∨ U_loop = 2 * 2 ∨ U_loop = 4 * 2) ∧
    (F_sq = 0 ∨ F_sq = 2 ∨ F_sq = 4) ∧
    (F_sq * (F_sq - 2) * (F_sq - 4) = 0) := by
  dsimp only
  have hprod : (s0 * s1) * (s1 * s2) * (s2 * s3) * (s3 * s0) = 1 := by
    calc (s0 * s1) * (s1 * s2) * (s2 * s3) * (s3 * s0)
        = s0 ^ 2 * s1 ^ 2 * s2 ^ 2 * s3 ^ 2 := by ring
      _ = 1 * 1 * 1 * 1 := by rw [hs0, hs1, hs2, hs3]
      _ = 1 := by ring
  have hU :
      ((1 - s0 * s1) + (1 - s1 * s2) + (1 - s2 * s3) + (1 - s3 * s0) = 0 * 2) ∨
      ((1 - s0 * s1) + (1 - s1 * s2) + (1 - s2 * s3) + (1 - s3 * s0) = 2 * 2) ∨
      ((1 - s0 * s1) + (1 - s1 * s2) + (1 - s2 * s3) + (1 - s3 * s0) = 4 * 2) := by
    rcases sq_eq_one_iff.mp hs0 with rfl | rfl <;>
      rcases sq_eq_one_iff.mp hs1 with rfl | rfl <;>
      rcases sq_eq_one_iff.mp hs2 with rfl | rfl <;>
      rcases sq_eq_one_iff.mp hs3 with rfl | rfl <;>
      norm_num
  refine ⟨hprod, hU, ?_, ?_⟩
  · rcases hU with h0 | h2 | h4
    · left; linarith
    · right; left; linarith
    · right; right; linarith
  · rcases hU with h0 | h2 | h4
    · rw [h0]; norm_num
    · rw [h2]; norm_num
    · rw [h4]; norm_num

/--
Theorem 1.4(b): Compensating-flip law on any 4-shift closed loop: a single parity flip (`1 ≤ F_sq`,
equivalently `2 ≤ U_loop`) forces at least two flips (`2 ≤ F_sq`, `4 ≤ U_loop`).
-/
theorem paper10_thm1_4_closed_loop_single_flip_forces_compensating_flip
    (U_loop F_sq : ℝ)
    (hF : F_sq = U_loop / 2)
    (heven : F_sq = 0 ∨ F_sq = 2 ∨ F_sq = 4)
    (hone : 1 ≤ F_sq) :
    (2 ≤ F_sq) ∧ (4 ≤ U_loop) := by
  rcases heven with rfl | rfl | rfl <;> constructor <;> linarith

/--
Theorem 1.4(c): Universal Commutative-Ring Arithmetic Bell-CHSH Constant Norm Identity (bipartite
form): over EVERY commutative ring `R`, whenever `s0^2 = s1^2 = t0^2 = t1^2 = 1`,
`(s0 * t0 + s0 * t1 + s1 * t0 - s1 * t1)^2 = 4`.
-/
theorem paper10_thm1_4_universal_commring_bell_chsh_bipartite_norm_four
    {R : Type*} [CommRing R] (s0 s1 t0 t1 : R)
    (hs0 : s0 ^ 2 = 1) (hs1 : s1 ^ 2 = 1) (ht0 : t0 ^ 2 = 1) (ht1 : t1 ^ 2 = 1) :
    (s0 * t0 + s0 * t1 + s1 * t0 - s1 * t1) ^ 2 = 4 := by
  calc (s0 * t0 + s0 * t1 + s1 * t0 - s1 * t1) ^ 2
      = s0 ^ 2 * (t0 ^ 2 + 2 * t0 * t1 + t1 ^ 2) +
        s1 ^ 2 * (t0 ^ 2 - 2 * t0 * t1 + t1 ^ 2) +
        2 * s0 * s1 * (t0 ^ 2 - t1 ^ 2) := by ring
    _ = 1 * (1 + 2 * t0 * t1 + 1) +
        1 * (1 - 2 * t0 * t1 + 1) +
        2 * s0 * s1 * (1 - 1) := by rw [hs0, hs1, ht0, ht1]
    _ = 4 := by ring

/--
Theorem 1.4(d): Universal Commutative-Ring Arithmetic Bell-CHSH Constant Norm Identity (cyclic
4-spin loop form): over EVERY commutative ring `R`, whenever `s1^2 = s2^2 = s3^2 = s4^2 = 1`,
`(s1 * s2 + s2 * s3 + s3 * s4 - s4 * s1)^2 = 4`.
-/
theorem paper10_thm1_4_universal_commring_cyclic_bell_chsh_norm_four
    {R : Type*} [CommRing R] (s1 s2 s3 s4 : R)
    (hs1 : s1 ^ 2 = 1) (hs2 : s2 ^ 2 = 1) (hs3 : s3 ^ 2 = 1) (hs4 : s4 ^ 2 = 1) :
    (s1 * s2 + s2 * s3 + s3 * s4 - s4 * s1) ^ 2 = 4 := by
  have h := paper10_thm1_4_universal_commring_bell_chsh_bipartite_norm_four
    s2 s4 s3 s1 hs2 hs4 hs3 hs1
  have heq : s1 * s2 + s2 * s3 + s3 * s4 - s4 * s1 =
      s2 * s3 + s2 * s1 + s4 * s3 - s4 * s1 := by ring
  rw [heq]
  exact h

/--
Theorem 1.4(e): Weighted rough-measure total Bell-CHSH second-moment energy conservation
`∑_{i ∈ S} w_i * (s0_i * t0_i + s0_i * t1_i + s1_i * t0_i - s1_i * t1_i)^2 = 4 * M_2`, holding
identically for arbitrary weights `w_i` without non-negativity or Chowla hypotheses.
-/
theorem paper10_thm1_4_weighted_rough_measure_bell_chsh_constant_energy
    {ι : Type*} (S : Finset ι) (w s0 s1 t0 t1 : ι → ℝ)
    (hs0 : ∀ i ∈ S, (s0 i) ^ 2 = 1)
    (hs1 : ∀ i ∈ S, (s1 i) ^ 2 = 1)
    (ht0 : ∀ i ∈ S, (t0 i) ^ 2 = 1)
    (ht1 : ∀ i ∈ S, (t1 i) ^ 2 = 1) :
    ∑ i ∈ S, w i * (s0 i * t0 i + s0 i * t1 i + s1 i * t0 i - s1 i * t1 i) ^ 2 =
      4 * (∑ i ∈ S, w i) := by
  calc ∑ i ∈ S, w i * (s0 i * t0 i + s0 i * t1 i + s1 i * t0 i - s1 i * t1 i) ^ 2
      = ∑ i ∈ S, 4 * w i := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          rw [paper10_thm1_4_universal_commring_bell_chsh_bipartite_norm_four
                (s0 i) (s1 i) (t0 i) (t1 i) (hs0 i hi) (hs1 i hi) (ht0 i hi) (ht1 i hi)]
          ring
    _ = 4 * (∑ i ∈ S, w i) := by rw [← Finset.mul_sum]

/--
Theorem 1.4(f): Pointwise bistate quantization `B ∈ {-2, +2}` from `B^2 = 4`, classical Bell
frustration bound `-2 * M_2 ≤ B_bar ≤ 2 * M_2`, and symmetric bistate pinch
`((1 - eps) / 2) * M_2 ≤ M_pos, M_neg` whenever `|B_bar| ≤ 2 * eps * M_2`.
-/
theorem paper10_thm1_4_bell_chsh_bistate_values_and_symmetric_frustration_pinch
    (B M2 M_pos M_neg B_bar eps : ℝ)
    (hBsq : B ^ 2 = 4)
    (hpos : 0 ≤ M_pos) (hneg : 0 ≤ M_neg)
    (hsum : M2 = M_pos + M_neg)
    (hBbar : B_bar = 2 * M_pos - 2 * M_neg) :
    (B = 2 ∨ B = -2) ∧
    (-2 * M2 ≤ B_bar ∧ B_bar ≤ 2 * M2) ∧
    (-2 * eps * M2 ≤ B_bar ∧ B_bar ≤ 2 * eps * M2 →
      ((1 - eps) / 2) * M2 ≤ M_pos ∧ ((1 - eps) / 2) * M2 ≤ M_neg) := by
  have hbistate : B = 2 ∨ B = -2 := by
    have hfac : (B - 2) * (B + 2) = 0 := by
      calc (B - 2) * (B + 2) = B ^ 2 - 4 := by ring
        _ = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  refine ⟨hbistate, ⟨by linarith, by linarith⟩, ?_⟩
  rintro ⟨hlo, hhi⟩
  exact ⟨by linarith, by linarith⟩

/--
Theorem 1.4(g): Concrete ferromagnetic `(+1, +1, +1, +1)` (`B = +2`, `U_loop = 0`) and frustrated
antiferromagnetic `(+1, -1, +1, -1)` (`B = -2`, `U_loop = 8`, `F_sq = 4`) witnesses.
-/
theorem paper10_thm1_4_ferromagnetic_and_antiferromagnetic_loop_chsh_witnesses :
    (((1 : ℤ) * 1 + 1 * 1 + 1 * 1 - 1 * 1 = 2) ∧
     ((1 - (1 : ℤ) * 1) + (1 - 1 * 1) + (1 - 1 * 1) + (1 - 1 * 1) = 0)) ∧
    (((1 : ℤ) * (-1) + (-1) * 1 + 1 * (-1) - (-1) * 1 = -2) ∧
     ((1 - (1 : ℤ) * (-1)) + (1 - (-1) * 1) + (1 - 1 * (-1)) + (1 - (-1) * 1) = 8)) := by
  exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

end GoldbachZfcReduction
