import GoldbachZfcReduction.Paper10PoincareMarkovAndRenormalization

open scoped BigOperators

/-
Module 4 (`Paper10FejerCurvatureAndFourLagJerk.lean`):
Standalone pure-ZFC formalization of Theorem 1.7 of Paper 10:
- Fejer triangular weight identity `2 * ∑_{k < n} (k + 1) = n * (n + 1)` and universal
  anti-frustration correlation floor `max_{1 ≤ h < L} C_h ≥ -(1 / (L - 1)) * M_2` (`-1 / 2` sharp
  at `L = 3`, forcing `≥ 1 / 4, 2 / 5, 9 / 20` same-sign pair density at `L = 3, 6, 11`).
- Exact second-difference discrete spin curvature
  `(s_2 - 2 * s_1 + s_0)^2 = 6 - 4 * (s_0 * s_1 + s_1 * s_2) + 2 * s_0 * s_2 = 4 - 6 * (s_0 * s_1 + s_1 * s_2) + 8 * F_3 ∈ [0, 16]`
  forcing `C_2 > +(3 / 5) * M_2`, zig-zag `Z_3 > (4 / 5) * M_2`, and `K_2 > (68 / 5) * M_2 = 13.6 * M_2`
  (vs random Chowla `6 * M_2`, sub-curvature cap `K_2 ≤ 6 * M_2 → C_1 ≥ -(1 / 6) * M_2`).
- Universal inductive all-`m` Boolean spin walk inequality
  `1 - (-1)^m * s_0 * s_m ≤ ∑_{j < m} (1 + s_j * s_{j + 1})` for ALL `m : ℕ` (forcing
  `(-1)^m * C_m > ((5 - m) / 5) * M_2` for `m = 1, 2, 3, 4`: `C_1 < -4/5, C_2 > +3/5, C_3 < -2/5, C_4 > +1/5`).
- Exact discrete third-difference spin jerk
  `(s_3 - 3 * s_2 + 3 * s_1 - s_0)^2 = 20 - 6 * (s_0 * s_1 + 3 * s_1 * s_2 + s_2 * s_3) + 6 * (s_0 * s_2 + s_1 * s_3) - 2 * s_0 * s_3 ∈ [0, 64]`
  forcing `J_3 > 52 * M_2` (vs random Chowla `20 * M_2`, sub-jerk cap `J_3 ≤ 20 * M_2 → C_1 ≥ -(4 / 15) * M_2`).
-/

namespace GoldbachZfcReduction

-- ============================================================================
-- Part I: Fejer Triangular Weights & Anti-Frustration Correlation Floor
-- ============================================================================

/--
Theorem 1.7(a): Fejer triangular off-diagonal weight identity `2 * ∑_{k < n} (k + 1) = n * (n + 1)`
and total square weight `(n + 1) + n * (n + 1) = (n + 1)^2` for all `n : ℕ`.
-/
theorem paper10_thm1_7_fejer_triangular_weight_identity (n : ℕ) :
    (2 * (∑ k ∈ Finset.range n, ((k : ℝ) + 1)) = (n : ℝ) * ((n : ℝ) + 1)) ∧
    (((n : ℝ) + 1) + (n : ℝ) * ((n : ℝ) + 1) = ((n : ℝ) + 1) ^ 2) := by
  refine ⟨?_, by ring⟩
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
      linarith

/--
Theorem 1.7(b): Universal Fejer anti-frustration correlation floor: for `n = L - 1 ≥ 1`,
`0 ≤ (n + 1) * M_2 + 2 * ∑_{k < n} (k + 1) * C_{n - k}` forces `max_{1 ≤ h ≤ n} C_h ≥ -(1 / n) * M_2`.
-/
theorem paper10_thm1_7_fejer_positivity_antifrustration_correlation_floor
    (n : ℕ) (hn : 1 ≤ n) (M2 C_max : ℝ) (C_rev : ℕ → ℝ)
    (hfej : 0 ≤ ((n : ℝ) + 1) * M2 + 2 * (∑ k ∈ Finset.range n, ((k : ℝ) + 1) * C_rev k))
    (hub : ∀ k ∈ Finset.range n, C_rev k ≤ C_max) :
    -((1 / (n : ℝ)) * M2) ≤ C_max := by
  have hterm : ∀ k ∈ Finset.range n, ((k : ℝ) + 1) * C_rev k ≤ ((k : ℝ) + 1) * C_max := by
    intro k hk
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    exact mul_le_mul_of_nonneg_left (hub k hk) (by linarith)
  have hsum :
      ∑ k ∈ Finset.range n, ((k : ℝ) + 1) * C_rev k ≤
        (∑ k ∈ Finset.range n, ((k : ℝ) + 1)) * C_max := by
    calc ∑ k ∈ Finset.range n, ((k : ℝ) + 1) * C_rev k
        ≤ ∑ k ∈ Finset.range n, ((k : ℝ) + 1) * C_max := Finset.sum_le_sum hterm
      _ = (∑ k ∈ Finset.range n, ((k : ℝ) + 1)) * C_max := by rw [← Finset.sum_mul]
  have htri := (paper10_thm1_7_fejer_triangular_weight_identity n).1
  have hprod_nn : 0 ≤ ((n : ℝ) + 1) * (M2 + (n : ℝ) * C_max) := by
    have h2 : 2 * (∑ k ∈ Finset.range n, ((k : ℝ) + 1) * C_rev k) ≤
        (2 * (∑ k ∈ Finset.range n, ((k : ℝ) + 1))) * C_max := by linarith
    rw [htri] at h2
    linarith
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : 0 < (n : ℝ) + 1 := by linarith
  have hlin_nn : 0 ≤ M2 + (n : ℝ) * C_max := by
    by_contra hneg
    push_neg at hneg
    have hbad : ((n : ℝ) + 1) * (M2 + (n : ℝ) * C_max) < 0 :=
      mul_neg_of_pos_of_neg hn1_pos hneg
    linarith
  have hinv_pos : 0 ≤ 1 / (n : ℝ) := le_of_lt (one_div_pos.mpr hn_pos)
  have hmul := mul_le_mul_of_nonneg_left hlin_nn hinv_pos
  have hc : (1 / (n : ℝ)) * ((n : ℝ) * C_max) = C_max := by
    rw [← mul_assoc, one_div_mul_cancel (ne_of_gt hn_pos), one_mul]
  have hexp : (1 / (n : ℝ)) * (M2 + (n : ℝ) * C_max) = (1 / (n : ℝ)) * M2 + C_max := by
    rw [mul_add, hc]
  rw [mul_zero, hexp] at hmul
  linarith

/--
Theorem 1.7(c): General weighted `L`-shift Fejer window non-negativity and exact commutative-ring
`L = 3` and `L = 4` Fejer autocorrelation expansions.
-/
theorem paper10_thm1_7_pointwise_fejer_window_square_expansion
    {R : Type*} [CommRing R] {ι : Type*} (S : Finset ι) (w : ι → ℝ) (s : ℕ → ι → ℝ)
    (L : ℕ) (s0 s1 s2 s3 : R)
    (hw : ∀ i ∈ S, 0 ≤ w i) :
    (0 ≤ ∑ i ∈ S, w i * (∑ r ∈ Finset.range L, s r i) ^ 2) ∧
    (s0 ^ 2 + s1 ^ 2 + s2 ^ 2 + 2 * ((s0 * s1 + s1 * s2) + s0 * s2) =
      (s0 + s1 + s2) ^ 2) ∧
    (s0 ^ 2 + s1 ^ 2 + s2 ^ 2 + s3 ^ 2 +
        2 * ((s0 * s1 + s1 * s2 + s2 * s3) + (s0 * s2 + s1 * s3) + s0 * s3) =
      (s0 + s1 + s2 + s3) ^ 2) := by
  refine ⟨Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)), by ring, by ring⟩

/--
Theorem 1.7(d): Fejer same-sign shift-pair density ladder `M_same ≥ ((1 - 1 / (L - 1)) / 2) * M_2`,
yielding `1 / 4`, `2 / 5`, `9 / 20` at `L = 3, 6, 11`, with exact `-1 / 2` boundary sharpness at `L = 3`.
-/
theorem paper10_thm1_7_fejer_same_sign_density_ladder_and_sharpness
    (M2 C_h M_same inv_n : ℝ)
    (hfloor : -(inv_n * M2) ≤ C_h)
    (hsame : M_same = (M2 + C_h) / 2) :
    (((1 - inv_n) / 2) * M2 ≤ M_same) ∧
    (((1 : ℝ) - 1 / 2) / 2 = 1 / 4 ∧ ((1 : ℝ) - 1 / 5) / 2 = 2 / 5 ∧
      ((1 : ℝ) - 1 / 10) / 2 = 9 / 20) ∧
    ((3 : ℝ) + 2 * (2 * (-1 / 2) + 1 * (-1 / 2)) = 0) := by
  have hrew : ((1 - inv_n) / 2) * M2 = (M2 - inv_n * M2) / 2 := by ring
  exact ⟨by linarith, ⟨by norm_num, by norm_num, by norm_num⟩, by norm_num⟩

-- ============================================================================
-- Part II: Second-Difference Discrete Spin Curvature & Zig-Zag Balance
-- ============================================================================

/--
Theorem 1.7(e): Pointwise second-difference discrete spin curvature identities: for unit spins
`s0^2 = s1^2 = s2^2 = 1`, with `F_3 = (1 + s0*s1)*(1 + s1*s2) / 4` and `Z_3 = (1 - s0*s1)*(1 - s1*s2) / 4`:
`(s2 - 2*s1 + s0)^2 = 6 - 4*(s0*s1 + s1*s2) + 2*s0*s2 = 4 - 6*(s0*s1 + s1*s2) + 8*F_3 = 4 - 4*F_3 + 12*Z_3 ∈ [0, 16]`.
-/
theorem paper10_thm1_7_pointwise_second_difference_spin_curvature_identities
    (s0 s1 s2 : ℝ) (hs0 : s0 ^ 2 = 1) (hs1 : s1 ^ 2 = 1) (hs2 : s2 ^ 2 = 1) :
    let F3 := ((1 + s0 * s1) * (1 + s1 * s2)) / 4
    let Z3 := ((1 - s0 * s1) * (1 - s1 * s2)) / 4
    ((s2 - 2 * s1 + s0) ^ 2 = 6 - 4 * (s0 * s1 + s1 * s2) + 2 * (s0 * s2)) ∧
    ((s2 - 2 * s1 + s0) ^ 2 = 4 - 6 * (s0 * s1 + s1 * s2) + 8 * F3) ∧
    ((s2 - 2 * s1 + s0) ^ 2 = 4 - 4 * F3 + 12 * Z3) ∧
    (4 * F3 = 1 + (s0 * s1 + s1 * s2) + s0 * s2 ∧
      4 * Z3 = 1 - (s0 * s1 + s1 * s2) + s0 * s2) ∧
    (0 ≤ F3 ∧ 0 ≤ Z3 ∧ 0 ≤ (s2 - 2 * s1 + s0) ^ 2 ∧ (s2 - 2 * s1 + s0) ^ 2 ≤ 16) := by
  dsimp only
  have hcurv : (s2 - 2 * s1 + s0) ^ 2 = 6 - 4 * (s0 * s1 + s1 * s2) + 2 * (s0 * s2) := by
    calc (s2 - 2 * s1 + s0) ^ 2
        = s0 ^ 2 + 4 * s1 ^ 2 + s2 ^ 2 - 4 * (s0 * s1 + s1 * s2) + 2 * (s0 * s2) := by ring
      _ = 1 + 4 * 1 + 1 - 4 * (s0 * s1 + s1 * s2) + 2 * (s0 * s2) := by rw [hs0, hs1, hs2]
      _ = 6 - 4 * (s0 * s1 + s1 * s2) + 2 * (s0 * s2) := by ring
  have hf_eq : 4 * (((1 + s0 * s1) * (1 + s1 * s2)) / 4) = 1 + (s0 * s1 + s1 * s2) + s0 * s2 := by
    calc 4 * (((1 + s0 * s1) * (1 + s1 * s2)) / 4)
        = 1 + (s0 * s1 + s1 * s2) + s0 * s1 ^ 2 * s2 := by ring
      _ = 1 + (s0 * s1 + s1 * s2) + s0 * 1 * s2 := by rw [hs1]
      _ = 1 + (s0 * s1 + s1 * s2) + s0 * s2 := by ring
  have hz_eq : 4 * (((1 - s0 * s1) * (1 - s1 * s2)) / 4) = 1 - (s0 * s1 + s1 * s2) + s0 * s2 := by
    calc 4 * (((1 - s0 * s1) * (1 - s1 * s2)) / 4)
        = 1 - (s0 * s1 + s1 * s2) + s0 * s1 ^ 2 * s2 := by ring
      _ = 1 - (s0 * s1 + s1 * s2) + s0 * 1 * s2 := by rw [hs1]
      _ = 1 - (s0 * s1 + s1 * s2) + s0 * s2 := by ring
  have hp01 : 0 ≤ 1 + s0 * s1 := by
    have hsq : 0 ≤ (s0 + s1) ^ 2 := sq_nonneg (s0 + s1)
    have hexp : (s0 + s1) ^ 2 = 2 * (1 + s0 * s1) := by
      calc (s0 + s1) ^ 2 = s0 ^ 2 + s1 ^ 2 + 2 * (s0 * s1) := by ring
        _ = 1 + 1 + 2 * (s0 * s1) := by rw [hs0, hs1]
        _ = 2 * (1 + s0 * s1) := by ring
    linarith
  have hp12 : 0 ≤ 1 + s1 * s2 := by
    have hsq : 0 ≤ (s1 + s2) ^ 2 := sq_nonneg (s1 + s2)
    have hexp : (s1 + s2) ^ 2 = 2 * (1 + s1 * s2) := by
      calc (s1 + s2) ^ 2 = s1 ^ 2 + s2 ^ 2 + 2 * (s1 * s2) := by ring
        _ = 1 + 1 + 2 * (s1 * s2) := by rw [hs1, hs2]
        _ = 2 * (1 + s1 * s2) := by ring
    linarith
  have hm01 : 0 ≤ 1 - s0 * s1 :=
    (paper10_thm1_5_unit_spin_domain_wall_subadditivity_and_nonnegativity s0 s1 s0 hs0 hs1 hs0).1
  have hm12 : 0 ≤ 1 - s1 * s2 :=
    (paper10_thm1_5_unit_spin_domain_wall_subadditivity_and_nonnegativity s1 s2 s1 hs1 hs2 hs1).1
  have hm02 : 0 ≤ 1 - s0 * s2 :=
    (paper10_thm1_5_unit_spin_domain_wall_subadditivity_and_nonnegativity s0 s2 s0 hs0 hs2 hs0).1
  have hf_nn : 0 ≤ ((1 + s0 * s1) * (1 + s1 * s2)) / 4 := by
    have hm := mul_nonneg hp01 hp12
    linarith
  have hz_nn : 0 ≤ ((1 - s0 * s1) * (1 - s1 * s2)) / 4 := by
    have hm := mul_nonneg hm01 hm12
    linarith
  exact ⟨hcurv, by linarith, by linarith, ⟨hf_eq, hz_eq⟩, ⟨hf_nn, hz_nn, sq_nonneg _, by linarith⟩⟩

/--
Theorem 1.7(f): Weighted rough-measure curvature, frozen, and zig-zag correlation balance
`K_2 = 6*M_2 - 4*(C_{1,L} + C_{1,R}) + 2*C_2 = 4*M_2 - 6*(C_{1,L} + C_{1,R}) + 8*F3_bar ∈ [0, 16*M_2]`.
-/
theorem paper10_thm1_7_weighted_rough_measure_curvature_balance
    {ι : Type*} (S : Finset ι) (w s0 s1 s2 : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hs : ∀ i ∈ S, (s0 i) ^ 2 = 1 ∧ (s1 i) ^ 2 = 1 ∧ (s2 i) ^ 2 = 1) :
    let M2 := ∑ i ∈ S, w i
    let C1L := ∑ i ∈ S, w i * (s0 i * s1 i)
    let C1R := ∑ i ∈ S, w i * (s1 i * s2 i)
    let C2 := ∑ i ∈ S, w i * (s0 i * s2 i)
    let K2 := ∑ i ∈ S, w i * (s2 i - 2 * s1 i + s0 i) ^ 2
    let F3_bar := ∑ i ∈ S, w i * (((1 + s0 i * s1 i) * (1 + s1 i * s2 i)) / 4)
    let Z3_bar := ∑ i ∈ S, w i * (((1 - s0 i * s1 i) * (1 - s1 i * s2 i)) / 4)
    (K2 = 6 * M2 - 4 * (C1L + C1R) + 2 * C2) ∧
    (K2 = 4 * M2 - 6 * (C1L + C1R) + 8 * F3_bar) ∧
    (4 * F3_bar = M2 + (C1L + C1R) + C2 ∧ 0 ≤ F3_bar) ∧
    (4 * Z3_bar = M2 - (C1L + C1R) + C2 ∧ 0 ≤ Z3_bar) ∧
    (4 * M2 - 6 * (C1L + C1R) ≤ K2 ∧ 0 ≤ K2 ∧ K2 ≤ 16 * M2) := by
  dsimp only
  set M2 := ∑ i ∈ S, w i
  set C1L := ∑ i ∈ S, w i * (s0 i * s1 i)
  set C1R := ∑ i ∈ S, w i * (s1 i * s2 i)
  set C2 := ∑ i ∈ S, w i * (s0 i * s2 i)
  set K2 := ∑ i ∈ S, w i * (s2 i - 2 * s1 i + s0 i) ^ 2
  set F3_bar := ∑ i ∈ S, w i * (((1 + s0 i * s1 i) * (1 + s1 i * s2 i)) / 4)
  set Z3_bar := ∑ i ∈ S, w i * (((1 - s0 i * s1 i) * (1 - s1 i * s2 i)) / 4)
  have hC1 : C1L + C1R = ∑ i ∈ S, (w i * (s0 i * s1 i) + w i * (s1 i * s2 i)) := by
    dsimp only [C1L, C1R]; rw [← Finset.sum_add_distrib]
  have hK2 : K2 = 6 * M2 - 4 * (C1L + C1R) + 2 * C2 := by
    have h6M : 6 * M2 = ∑ i ∈ S, 6 * w i := by dsimp only [M2]; rw [Finset.mul_sum]
    have h4C1 : 4 * (C1L + C1R) = ∑ i ∈ S, 4 * (w i * (s0 i * s1 i) + w i * (s1 i * s2 i)) := by
      rw [hC1, Finset.mul_sum]
    have h2C2 : 2 * C2 = ∑ i ∈ S, 2 * (w i * (s0 i * s2 i)) := by dsimp only [C2]; rw [Finset.mul_sum]
    rw [h6M, h4C1, h2C2, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    dsimp only [K2]
    refine Finset.sum_congr rfl ?_
    intro i hi
    obtain ⟨h0, h1, h2⟩ := hs i hi
    have hpt := (paper10_thm1_7_pointwise_second_difference_spin_curvature_identities
      (s0 i) (s1 i) (s2 i) h0 h1 h2).1
    rw [hpt]
    ring
  have hF3_eq : 4 * F3_bar = M2 + (C1L + C1R) + C2 := by
    dsimp only [F3_bar, M2, C2]
    rw [Finset.mul_sum, hC1, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i hi
    obtain ⟨h0, h1, h2⟩ := hs i hi
    have hpt := (paper10_thm1_7_pointwise_second_difference_spin_curvature_identities
      (s0 i) (s1 i) (s2 i) h0 h1 h2).2.2.2.1.1
    calc 4 * (w i * (((1 + s0 i * s1 i) * (1 + s1 i * s2 i)) / 4))
        = w i * (4 * (((1 + s0 i * s1 i) * (1 + s1 i * s2 i)) / 4)) := by ring
      _ = w i * (1 + (s0 i * s1 i + s1 i * s2 i) + s0 i * s2 i) := by rw [hpt]
      _ = w i + (w i * (s0 i * s1 i) + w i * (s1 i * s2 i)) + w i * (s0 i * s2 i) := by ring
  have hZ3_eq : 4 * Z3_bar = M2 - (C1L + C1R) + C2 := by
    dsimp only [Z3_bar, M2, C2]
    rw [Finset.mul_sum, hC1, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i hi
    obtain ⟨h0, h1, h2⟩ := hs i hi
    have hpt := (paper10_thm1_7_pointwise_second_difference_spin_curvature_identities
      (s0 i) (s1 i) (s2 i) h0 h1 h2).2.2.2.1.2
    calc 4 * (w i * (((1 - s0 i * s1 i) * (1 - s1 i * s2 i)) / 4))
        = w i * (4 * (((1 - s0 i * s1 i) * (1 - s1 i * s2 i)) / 4)) := by ring
      _ = w i * (1 - (s0 i * s1 i + s1 i * s2 i) + s0 i * s2 i) := by rw [hpt]
      _ = w i - (w i * (s0 i * s1 i) + w i * (s1 i * s2 i)) + w i * (s0 i * s2 i) := by ring
  have hF3_nn : 0 ≤ F3_bar := by
    dsimp only [F3_bar]
    refine Finset.sum_nonneg ?_
    intro i hi
    obtain ⟨h0, h1, h2⟩ := hs i hi
    exact mul_nonneg (hw i hi)
      (paper10_thm1_7_pointwise_second_difference_spin_curvature_identities
        (s0 i) (s1 i) (s2 i) h0 h1 h2).2.2.2.2.1
  have hZ3_nn : 0 ≤ Z3_bar := by
    dsimp only [Z3_bar]
    refine Finset.sum_nonneg ?_
    intro i hi
    obtain ⟨h0, h1, h2⟩ := hs i hi
    exact mul_nonneg (hw i hi)
      (paper10_thm1_7_pointwise_second_difference_spin_curvature_identities
        (s0 i) (s1 i) (s2 i) h0 h1 h2).2.2.2.2.2.1
  have hK2_nn : 0 ≤ K2 :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))
  have hK2_hi : K2 ≤ 16 * M2 := by
    dsimp only [K2, M2]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro i hi
    obtain ⟨h0, h1, h2⟩ := hs i hi
    have h16 := (paper10_thm1_7_pointwise_second_difference_spin_curvature_identities
      (s0 i) (s1 i) (s2 i) h0 h1 h2).2.2.2.2.2.2.2
    calc w i * (s2 i - 2 * s1 i + s0 i) ^ 2 ≤ w i * 16 := mul_le_mul_of_nonneg_left h16 (hw i hi)
      _ = 16 * w i := by ring
  exact ⟨hK2, by linarith, ⟨hF3_eq, hF3_nn⟩, ⟨hZ3_eq, hZ3_nn⟩, ⟨by linarith, hK2_nn, hK2_hi⟩⟩

/--
Theorem 1.7(g): Anti-parity polarization `C_{1,L}, C_{1,R} < -(4 / 5) * M_2` forces positive lag-2
rebound `C_2 > +(3 / 5) * M_2`, zig-zag dominance `Z3_bar > (4 / 5) * M_2`, and super-random
second-difference curvature `K_2 > (68 / 5) * M_2 = 13.6 * M_2` (vs random Chowla `6 * M_2`).
-/
theorem paper10_thm1_7_antiparity_forces_step2_zigzag_and_sixty_eight_fifths_curvature
    (M2 C1L C1R C2 K2 F3_bar Z3_bar : ℝ)
    (_hM2 : 0 < M2)
    (hK2 : K2 = 6 * M2 - 4 * (C1L + C1R) + 2 * C2)
    (hF3_eq : 4 * F3_bar = M2 + (C1L + C1R) + C2)
    (hF3_nn : 0 ≤ F3_bar)
    (hZ3_eq : 4 * Z3_bar = M2 - (C1L + C1R) + C2)
    (hC1L : C1L < -(4 / 5) * M2)
    (hC1R : C1R < -(4 / 5) * M2) :
    ((3 / 5) * M2 < C2) ∧
    ((4 / 5) * M2 < Z3_bar) ∧
    ((68 / 5) * M2 < K2) := by
  exact ⟨by linarith, by linarith, by linarith⟩

/--
Theorem 1.7(h): Sub-curvature cap `K_2 ≤ kappa * M_2` forces `C_1 ≥ -((kappa - 4) / 12) * M_2`, so
random Chowla curvature `K_2 ≤ 6 * M_2` forces `C_1 ≥ -(1 / 6) * M_2 > -(4 / 5) * M_2`, yielding the
parameter-free dichotomy `-(4 / 5) * M_2 ≤ C_1 ∨ (68 / 5) * M_2 < K_2` and Neel `(+1, -1, +1)` `16` sharpness.
-/
theorem paper10_thm1_7_subcurvature_chowla_cap_and_dichotomy
    (M2 C1 K2 kappa : ℝ)
    (hM2 : 0 < M2)
    (hlo : 4 * M2 - 12 * C1 ≤ K2) :
    (K2 ≤ kappa * M2 → -((kappa - 4) / 12) * M2 ≤ C1) ∧
    (K2 ≤ 6 * M2 → -(1 / 6) * M2 ≤ C1 ∧ -(4 / 5) * M2 < C1) ∧
    (-(4 / 5) * M2 ≤ C1 ∨ (68 / 5) * M2 < K2) ∧
    (((1 : ℝ) - 2 * (-1) + 1) ^ 2 = 16) := by
  have hgen : K2 ≤ kappa * M2 → -((kappa - 4) / 12) * M2 ≤ C1 := by
    intro hhi
    have hrew : -((kappa - 4) / 12) * M2 = (4 * M2 - kappa * M2) / 12 := by ring
    linarith
  refine ⟨hgen, ?_, ?_, by norm_num⟩
  · intro h6
    exact ⟨by linarith, by linarith⟩
  · by_cases h : -(4 / 5) * M2 ≤ C1
    · exact Or.inl h
    · push_neg at h
      exact Or.inr (by linarith)

-- ============================================================================
-- Part III: Universal Inductive All-m Spin Walk & Discrete Spin Jerk
-- ============================================================================

/--
Theorem 1.7(i): Universal inductive all-`m` Boolean spin walk inequality: for EVERY `m : ℕ` and
every unit spin sequence `s : ℕ → ℝ` (`∀ j ≤ m, (s j)^2 = 1`),
`1 - (-1)^m * s 0 * s m ≤ ∑_{j < m} (1 + s j * s (j + 1))`.
-/
theorem paper10_thm1_7_universal_inductive_all_m_boolean_spin_walk_inequality
    (m : ℕ) (s : ℕ → ℝ)
    (hs : ∀ j ≤ m, (s j) ^ 2 = 1) :
    1 - (-1 : ℝ) ^ m * s 0 * s m ≤ ∑ j ∈ Finset.range m, (1 + s j * s (j + 1)) := by
  induction m with
  | zero =>
      have h0 : s 0 * s 0 = 1 := by
        calc s 0 * s 0 = (s 0) ^ 2 := by ring
          _ = 1 := hs 0 (le_refl 0)
      simp only [pow_zero, one_mul, Finset.range_zero, Finset.sum_empty]
      linarith
  | succ m ih =>
      have hih : 1 - (-1 : ℝ) ^ m * s 0 * s m ≤
          ∑ j ∈ Finset.range m, (1 + s j * s (j + 1)) :=
        ih (fun j hj => hs j (Nat.le_succ_of_le hj))
      let u : ℝ := (-1 : ℝ) ^ m * s 0
      let v : ℝ := s m
      let z : ℝ := s (m + 1)
      have hu : u ^ 2 = 1 := by
        dsimp only [u]
        have hneg1 : (-1 : ℝ) ^ 2 = 1 := by norm_num
        have hm1 : ((-1 : ℝ) ^ m) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm m 2, pow_mul, hneg1, one_pow]
        calc ((-1 : ℝ) ^ m * s 0) ^ 2 = ((-1 : ℝ) ^ m) ^ 2 * (s 0) ^ 2 := by ring
          _ = 1 * 1 := by rw [hm1, hs 0 (Nat.zero_le _)]
          _ = 1 := by ring
      have hv : v ^ 2 = 1 := hs m (Nat.le_succ m)
      have hz : z ^ 2 = 1 := hs (m + 1) (le_refl (m + 1))
      have h1 : 2 * (1 - u * v) = (u - v) ^ 2 := by
        symm
        calc (u - v) ^ 2 = u ^ 2 + v ^ 2 - 2 * u * v := by ring
          _ = 1 + 1 - 2 * u * v := by rw [hu, hv]
          _ = 2 * (1 - u * v) := by ring
      have h2 : 2 * (1 + v * z) = (v + z) ^ 2 := by
        symm
        calc (v + z) ^ 2 = v ^ 2 + z ^ 2 + 2 * v * z := by ring
          _ = 1 + 1 + 2 * v * z := by rw [hv, hz]
          _ = 2 * (1 + v * z) := by ring
      have hprod :
          4 * ((1 - u * v) + (1 + v * z) - (1 + u * z)) = (u - v) ^ 2 * (v + z) ^ 2 := by
        symm
        calc (u - v) ^ 2 * (v + z) ^ 2
            = (2 * (1 - u * v)) * (2 * (1 + v * z)) := by rw [← h1, ← h2]
          _ = 4 * (1 + v * z - u * v - u * v ^ 2 * z) := by ring
          _ = 4 * ((1 - u * v) + (1 + v * z) - (1 + u * z)) := by rw [hv]; ring
      have hnn : 0 ≤ (u - v) ^ 2 * (v + z) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
      have hstep : 1 + u * z ≤ (1 - u * v) + (1 + v * z) := by linarith
      have hpow : 1 - (-1 : ℝ) ^ (m + 1) * s 0 * s (m + 1) = 1 + u * z := by
        dsimp only [u, z]
        rw [pow_succ]
        ring
      rw [Finset.sum_range_succ, hpow]
      dsimp only [u, v, z] at hstep ⊢
      exact le_trans hstep (add_le_add_right hih (1 + s m * s (m + 1)))

/--
Theorem 1.7(j): Weighted rough-measure all-`m` signed correlation inequality
`M_2 - (-1)^m * C_m ≤ ∑_{j < m} (M_2 + C_{j, j + 1})`, forcing `(-1)^m * C_m > ((5 - m) / 5) * M_2`
for every `m ≥ 1` under shift-symmetric `C_1 < -(4 / 5) * M_2`.
-/
theorem paper10_thm1_7_weighted_all_m_signed_correlation_cascade
    {ι : Type*} (S : Finset ι) (w : ι → ℝ) (s : ℕ → ι → ℝ)
    (m : ℕ) (M2 C1 Cm : ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hs : ∀ j ≤ m, ∀ i ∈ S, (s j i) ^ 2 = 1) :
    ((∑ i ∈ S, w i) - (-1 : ℝ) ^ m * (∑ i ∈ S, w i * (s 0 i * s m i)) ≤
      ∑ j ∈ Finset.range m, ((∑ i ∈ S, w i) + ∑ i ∈ S, w i * (s j i * s (j + 1) i))) ∧
    (1 ≤ m → 0 < M2 → C1 < -(4 / 5) * M2 →
      M2 - (-1 : ℝ) ^ m * Cm ≤ (m : ℝ) * (M2 + C1) →
        (((5 : ℝ) - (m : ℝ)) / 5) * M2 < (-1 : ℝ) ^ m * Cm) := by
  have h1 :
      ∑ i ∈ S, w i * (1 - (-1 : ℝ) ^ m * s 0 i * s m i) ≤
        ∑ i ∈ S, w i * (∑ j ∈ Finset.range m, (1 + s j i * s (j + 1) i)) := by
    refine Finset.sum_le_sum ?_
    intro i hi
    have hpt := paper10_thm1_7_universal_inductive_all_m_boolean_spin_walk_inequality
      m (fun j => s j i) (fun j hj => hs j hj i hi)
    exact mul_le_mul_of_nonneg_left hpt (hw i hi)
  have hlhs :
      ∑ i ∈ S, w i * (1 - (-1 : ℝ) ^ m * s 0 i * s m i) =
        (∑ i ∈ S, w i) - (-1 : ℝ) ^ m * (∑ i ∈ S, w i * (s 0 i * s m i)) := by
    calc ∑ i ∈ S, w i * (1 - (-1 : ℝ) ^ m * s 0 i * s m i)
        = ∑ i ∈ S, (w i - (-1 : ℝ) ^ m * (w i * (s 0 i * s m i))) :=
            Finset.sum_congr rfl (fun _ _ => by ring)
      _ = (∑ i ∈ S, w i) - (-1 : ℝ) ^ m * (∑ i ∈ S, w i * (s 0 i * s m i)) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hrhs :
      ∑ i ∈ S, w i * (∑ j ∈ Finset.range m, (1 + s j i * s (j + 1) i)) =
        ∑ j ∈ Finset.range m, ((∑ i ∈ S, w i) + ∑ i ∈ S, w i * (s j i * s (j + 1) i)) := by
    calc ∑ i ∈ S, w i * (∑ j ∈ Finset.range m, (1 + s j i * s (j + 1) i))
        = ∑ i ∈ S, ∑ j ∈ Finset.range m, (w i + w i * (s j i * s (j + 1) i)) := by
            refine Finset.sum_congr rfl ?_
            intro i _
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun _ _ => by ring)
      _ = ∑ j ∈ Finset.range m, ∑ i ∈ S, (w i + w i * (s j i * s (j + 1) i)) := by
            rw [Finset.sum_comm]
      _ = ∑ j ∈ Finset.range m, ((∑ i ∈ S, w i) + ∑ i ∈ S, w i * (s j i * s (j + 1) i)) := by
            refine Finset.sum_congr rfl ?_
            intro j _
            rw [Finset.sum_add_distrib]
  refine ⟨by linarith, ?_⟩
  intro hm hM2 hC1 hwalk
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hstep : M2 + C1 < (1 / 5) * M2 := by linarith
  have hmul : (m : ℝ) * (M2 + C1) < (m : ℝ) * ((1 / 5) * M2) :=
    mul_lt_mul_of_pos_left hstep hm_pos
  have hrew : (((5 : ℝ) - (m : ℝ)) / 5) * M2 = M2 - (m : ℝ) * ((1 / 5) * M2) := by ring
  linarith

/--
Theorem 1.7(k): Deterministic four-lag correlation sign-alternation cascade under anti-parity
polarization `C_1 < -(4 / 5) * M_2`: `C_2 > +(3 / 5) * M_2`, `C_3 < -(2 / 5) * M_2`, and `C_4 > +(1 / 5) * M_2`.
-/
theorem paper10_thm1_7_four_lag_explicit_sign_alternation_cascade
    (M2 C1 C2 C3 C4 : ℝ)
    (_hM2 : 0 < M2)
    (hw2 : M2 - C2 ≤ 2 * (M2 + C1))
    (hw3 : M2 + C3 ≤ 3 * (M2 + C1))
    (hw4 : M2 - C4 ≤ 4 * (M2 + C1))
    (hC1 : C1 < -(4 / 5) * M2) :
    (C1 < -(4 / 5) * M2) ∧
    ((3 / 5) * M2 < C2) ∧
    (C3 < -(2 / 5) * M2) ∧
    ((1 / 5) * M2 < C4) := by
  exact ⟨hC1, by linarith, by linarith, by linarith⟩

/--
Theorem 1.7(l): Pointwise discrete third-difference spin jerk identity
`(s3 - 3*s2 + 3*s1 - s0)^2 = 20 - 6*(s0*s1 + 3*s1*s2 + s2*s3) + 6*(s0*s2 + s1*s3) - 2*s0*s3`
and sharp pointwise range `[0, 64]`.
-/
theorem paper10_thm1_7_pointwise_third_difference_spin_jerk_identity_and_range
    (s0 s1 s2 s3 : ℝ)
    (hs0 : s0 ^ 2 = 1) (hs1 : s1 ^ 2 = 1) (hs2 : s2 ^ 2 = 1) (hs3 : s3 ^ 2 = 1) :
    ((s3 - 3 * s2 + 3 * s1 - s0) ^ 2 =
      20 - 6 * (s0 * s1 + 3 * (s1 * s2) + s2 * s3) + 6 * (s0 * s2 + s1 * s3) - 2 * (s0 * s3)) ∧
    (0 ≤ (s3 - 3 * s2 + 3 * s1 - s0) ^ 2 ∧ (s3 - 3 * s2 + 3 * s1 - s0) ^ 2 ≤ 64) := by
  have hid : (s3 - 3 * s2 + 3 * s1 - s0) ^ 2 =
      20 - 6 * (s0 * s1 + 3 * (s1 * s2) + s2 * s3) + 6 * (s0 * s2 + s1 * s3) - 2 * (s0 * s3) := by
    calc (s3 - 3 * s2 + 3 * s1 - s0) ^ 2
        = s0 ^ 2 + 9 * s1 ^ 2 + 9 * s2 ^ 2 + s3 ^ 2 -
            6 * (s0 * s1 + 3 * (s1 * s2) + s2 * s3) + 6 * (s0 * s2 + s1 * s3) - 2 * (s0 * s3) := by ring
      _ = 1 + 9 * 1 + 9 * 1 + 1 -
            6 * (s0 * s1 + 3 * (s1 * s2) + s2 * s3) + 6 * (s0 * s2 + s1 * s3) - 2 * (s0 * s3) := by
            rw [hs0, hs1, hs2, hs3]
      _ = 20 - 6 * (s0 * s1 + 3 * (s1 * s2) + s2 * s3) + 6 * (s0 * s2 + s1 * s3) - 2 * (s0 * s3) := by ring
  have h64 : (s3 - 3 * s2 + 3 * s1 - s0) ^ 2 ≤ 64 := by
    rcases sq_eq_one_iff.mp hs0 with rfl | rfl <;>
    rcases sq_eq_one_iff.mp hs1 with rfl | rfl <;>
    rcases sq_eq_one_iff.mp hs2 with rfl | rfl <;>
    rcases sq_eq_one_iff.mp hs3 with rfl | rfl <;>
    norm_num
  exact ⟨hid, ⟨sq_nonneg _, h64⟩⟩

/--
Theorem 1.7(m): Weighted rough-measure third-difference spin jerk expansion
`J_3 ∈ [0, 64 * M_2]` and universal shift-symmetric lower bound `4 * M_2 - 60 * C_1 ≤ J_3`.
-/
theorem paper10_thm1_7_weighted_rough_measure_spin_jerk_identity_and_lower_bound
    {ι : Type*} (S : Finset ι) (w s0 s1 s2 s3 : ι → ℝ)
    (M2s C1 C2 C3 J3s : ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hs : ∀ i ∈ S, (s0 i) ^ 2 = 1 ∧ (s1 i) ^ 2 = 1 ∧ (s2 i) ^ 2 = 1 ∧ (s3 i) ^ 2 = 1) :
    let M2 := ∑ i ∈ S, w i
    let C01 := ∑ i ∈ S, w i * (s0 i * s1 i)
    let C12 := ∑ i ∈ S, w i * (s1 i * s2 i)
    let C23 := ∑ i ∈ S, w i * (s2 i * s3 i)
    let C02 := ∑ i ∈ S, w i * (s0 i * s2 i)
    let C13 := ∑ i ∈ S, w i * (s1 i * s3 i)
    let C03 := ∑ i ∈ S, w i * (s0 i * s3 i)
    let J3 := ∑ i ∈ S, w i * (s3 i - 3 * s2 i + 3 * s1 i - s0 i) ^ 2
    (J3 = 20 * M2 - 6 * (C01 + 3 * C12 + C23) + 6 * (C02 + C13) - 2 * C03 ∧
      0 ≤ J3 ∧ J3 ≤ 64 * M2) ∧
    (0 ≤ M2s + 2 * C1 + C2 → M2s + C3 ≤ 3 * (M2s + C1) →
      J3s = 20 * M2s - 30 * C1 + 12 * C2 - 2 * C3 → 4 * M2s - 60 * C1 ≤ J3s) := by
  dsimp only
  set M2 := ∑ i ∈ S, w i
  set C01 := ∑ i ∈ S, w i * (s0 i * s1 i)
  set C12 := ∑ i ∈ S, w i * (s1 i * s2 i)
  set C23 := ∑ i ∈ S, w i * (s2 i * s3 i)
  set C02 := ∑ i ∈ S, w i * (s0 i * s2 i)
  set C13 := ∑ i ∈ S, w i * (s1 i * s3 i)
  set C03 := ∑ i ∈ S, w i * (s0 i * s3 i)
  set J3 := ∑ i ∈ S, w i * (s3 i - 3 * s2 i + 3 * s1 i - s0 i) ^ 2
  have h20M : 20 * M2 = ∑ i ∈ S, 20 * w i := by dsimp only [M2]; rw [Finset.mul_sum]
  have h6C1 : 6 * (C01 + 3 * C12 + C23) =
      ∑ i ∈ S, 6 * (w i * (s0 i * s1 i) + 3 * (w i * (s1 i * s2 i)) + w i * (s2 i * s3 i)) := by
    have h3 : 3 * C12 = ∑ i ∈ S, 3 * (w i * (s1 i * s2 i)) := by dsimp only [C12]; rw [Finset.mul_sum]
    dsimp only [C01, C23]
    rw [h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  have h6C2 : 6 * (C02 + C13) = ∑ i ∈ S, 6 * (w i * (s0 i * s2 i) + w i * (s1 i * s3 i)) := by
    dsimp only [C02, C13]; rw [← Finset.sum_add_distrib, Finset.mul_sum]
  have h2C3 : 2 * C03 = ∑ i ∈ S, 2 * (w i * (s0 i * s3 i)) := by dsimp only [C03]; rw [Finset.mul_sum]
  have hJ3 : J3 = 20 * M2 - 6 * (C01 + 3 * C12 + C23) + 6 * (C02 + C13) - 2 * C03 := by
    rw [h20M, h6C1, h6C2, h2C3, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
    dsimp only [J3]
    refine Finset.sum_congr rfl ?_
    intro i hi
    obtain ⟨h0, h1, h2, h3⟩ := hs i hi
    have hpt := (paper10_thm1_7_pointwise_third_difference_spin_jerk_identity_and_range
      (s0 i) (s1 i) (s2 i) (s3 i) h0 h1 h2 h3).1
    rw [hpt]
    ring
  have hJ3_nn : 0 ≤ J3 := Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))
  have hJ3_hi : J3 ≤ 64 * M2 := by
    dsimp only [J3, M2]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro i hi
    obtain ⟨h0, h1, h2, h3⟩ := hs i hi
    have h64 := (paper10_thm1_7_pointwise_third_difference_spin_jerk_identity_and_range
      (s0 i) (s1 i) (s2 i) (s3 i) h0 h1 h2 h3).2.2
    calc w i * (s3 i - 3 * s2 i + 3 * s1 i - s0 i) ^ 2
        ≤ w i * 64 := mul_le_mul_of_nonneg_left h64 (hw i hi)
      _ = 64 * w i := by ring
  exact ⟨⟨hJ3, hJ3_nn, hJ3_hi⟩, fun _ _ _ => by linarith⟩

/--
Theorem 1.7(n): Anti-parity polarization `C_1 < -(4 / 5) * M_2` forces super-random discrete
third-difference spin jerk `J_3 > 52 * M_2` (`2.6x` above random Chowla `20 * M_2`).
-/
theorem paper10_thm1_7_antiparity_forces_fifty_two_spin_jerk
    (M2 C1 J3 : ℝ)
    (_hM2 : 0 < M2)
    (hlo : 4 * M2 - 60 * C1 ≤ J3)
    (hC1 : C1 < -(4 / 5) * M2) :
    52 * M2 < J3 := by
  linarith

/--
Theorem 1.7(o): Sub-jerk cap `J_3 ≤ gamma * M_2` forces `C_1 ≥ -((gamma - 4) / 60) * M_2`, so
random Chowla jerk `J_3 ≤ 20 * M_2` forces `C_1 ≥ -(4 / 15) * M_2 > -(4 / 5) * M_2`, yielding the
parameter-free dichotomy `-(4 / 5) * M_2 ≤ C_1 ∨ 52 * M_2 < J_3`.
-/
theorem paper10_thm1_7_subjerk_chowla_twenty_cap_and_dichotomy
    (M2 C1 J3 gamma : ℝ)
    (hM2 : 0 < M2)
    (hlo : 4 * M2 - 60 * C1 ≤ J3) :
    (J3 ≤ gamma * M2 → -((gamma - 4) / 60) * M2 ≤ C1) ∧
    (J3 ≤ 20 * M2 → -(4 / 15) * M2 ≤ C1 ∧ -(4 / 5) * M2 < C1) ∧
    (-(4 / 5) * M2 ≤ C1 ∨ 52 * M2 < J3) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hhi
    have hrew : -((gamma - 4) / 60) * M2 = (4 * M2 - gamma * M2) / 60 := by ring
    linarith
  · intro h20
    exact ⟨by linarith, by linarith⟩
  · by_cases h : -(4 / 5) * M2 ≤ C1
    · exact Or.inl h
    · push_neg at h
      exact Or.inr (by linarith)

/--
Theorem 1.7(p): 4-point alternating Neel `(+1, -1, +1, -1)` `64`-jerk maximum sharpness witness
and ferromagnetic `(+1, +1, +1, +1)` `0`-jerk minimum sharpness witness.
-/
theorem paper10_thm1_7_four_point_neel_sixty_four_spin_jerk_sharpness :
    (((-1 : ℝ) - 3 * 1 + 3 * (-1) - 1) ^ 2 = 64) ∧
    ((20 : ℝ) - 6 * (1 * (-1) + 3 * ((-1) * 1) + 1 * (-1)) +
      6 * (1 * 1 + (-1) * (-1)) - 2 * (1 * (-1)) = 64) ∧
    (((1 : ℝ) - 3 * 1 + 3 * 1 - 1) ^ 2 = 0) := by
  exact ⟨by norm_num, by norm_num, by norm_num⟩

end GoldbachZfcReduction
