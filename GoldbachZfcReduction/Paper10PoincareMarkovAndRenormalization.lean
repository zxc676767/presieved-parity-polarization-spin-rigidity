import GoldbachZfcReduction.Paper10VarianceBellChshAndKurtosis

open scoped BigOperators

/-
Module 3 (`Paper10PoincareMarkovAndRenormalization.lean`):
Standalone pure-ZFC formalization of Theorems 1.5 and 1.6 of Paper 10:
- Theorem 1.5: Case-split-free unit-spin domain-wall subadditivity, discrete 1D shift-interval
  Poincare domain-wall inequality `K^2 - (∑_{r < K} s_r)^2 ≤ 2 * K * (K - 1) * D_K` (forcing
  expected window domain-wall energy `D_bar > ((1 - eps^2) / 2) * M_2`, `> (12 / 25) * M_2 = 48%`
  at `eps = 1 / 5`), mixed-window discrete spectral gap `K^2 - (∑_{r < K} s_r)^2 ≥ 4` whenever
  two opposite spins exist, weighted Markov non-frozen window theorem (`≥ (24 / 25) * M_2 = 96%`
  mixed and `> (19 / 25) * M_2 = 76%` base-negative mixed joint core at `eps = 1 / 5`, forbidding
  simultaneous parity freeze whenever `V_K ≤ (4 / 5) * M_2`, plus parameter-free `9 / 25` vs
  `16 / 25` and `11 / 25` dichotomy).
- Theorem 1.6: Multi-scale block renormalization exact double-sum variance-drop identity
  `2 * (B * ∑_{b < B} s_b^2 - (∑_{b < B} s_b)^2) = ∑_{b1 < B} ∑_{b2 < B} (s_{b1} - s_{b2})^2 ≥ 0`,
  weighted rough-measure scale monotonicity `V_{B * K} ≤ V_K`, two-block oscillation-covariance
  identities, anti-parity long-range inter-block covariance floors `> (3 / 25) * M_2` (`B = 3`)
  and `> (1 / 3) * M_2` (`B = 25`, `300` unordered distinct block pairs), and coarse-to-fine
  renormalization dichotomy.
-/

namespace GoldbachZfcReduction

-- ============================================================================
-- Theorem 1.5: Discrete 1D Poincare Domain-Wall & Markov Non-Frozen Windows
-- ============================================================================

/--
Theorem 1.5(a): Case-split-free unit-spin domain-wall non-negativity and triangle subadditivity
`1 - u * w ≤ (1 - u * v) + (1 - v * w)` via `4 * ((1 - u*v) + (1 - v*w) - (1 - u*w)) = (u - v)^2 * (v - w)^2 ≥ 0`.
-/
theorem paper10_thm1_5_unit_spin_domain_wall_subadditivity_and_nonnegativity
    (u v w : ℝ) (hu : u ^ 2 = 1) (hv : v ^ 2 = 1) (hw : w ^ 2 = 1) :
    (0 ≤ 1 - u * v) ∧ (1 - u * w ≤ (1 - u * v) + (1 - v * w)) := by
  have h1 : 2 * (1 - u * v) = (u - v) ^ 2 := by
    symm
    calc (u - v) ^ 2 = u ^ 2 + v ^ 2 - 2 * u * v := by ring
      _ = 1 + 1 - 2 * u * v := by rw [hu, hv]
      _ = 2 * (1 - u * v) := by ring
  have h2 : 2 * (1 - v * w) = (v - w) ^ 2 := by
    symm
    calc (v - w) ^ 2 = v ^ 2 + w ^ 2 - 2 * v * w := by ring
      _ = 1 + 1 - 2 * v * w := by rw [hv, hw]
      _ = 2 * (1 - v * w) := by ring
  have hprod :
      4 * ((1 - u * v) + (1 - v * w) - (1 - u * w)) = (u - v) ^ 2 * (v - w) ^ 2 := by
    symm
    calc (u - v) ^ 2 * (v - w) ^ 2
        = (2 * (1 - u * v)) * (2 * (1 - v * w)) := by rw [← h1, ← h2]
      _ = 4 * (1 - u * v - v * w + u * v ^ 2 * w) := by ring
      _ = 4 * ((1 - u * v) + (1 - v * w) - (1 - u * w)) := by rw [hv]; ring
  have hnn1 : 0 ≤ (u - v) ^ 2 := sq_nonneg _
  have hnn_prod : 0 ≤ (u - v) ^ 2 * (v - w) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  exact ⟨by linarith, by linarith⟩

/--
Theorem 1.5(b): Inductive pair-to-chain spin disagreement bound: for every `K : ℕ`, unit spin
sequence `s` (`∀ r < K, (s r)^2 = 1`), and `i, j ∈ range K`,
`1 - s i * s j ≤ ∑ r ∈ range (K - 1), (1 - s r * s (r + 1))`.
-/
theorem paper10_thm1_5_all_pair_disagreement_bounded_by_chain_domain_walls
    (K : ℕ) (s : ℕ → ℝ)
    (hs : ∀ r < K, (s r) ^ 2 = 1) :
    ∀ i ∈ Finset.range K, ∀ j ∈ Finset.range K,
      1 - s i * s j ≤ ∑ r ∈ Finset.range (K - 1), (1 - s r * s (r + 1)) := by
  have hstep_nn : ∀ r < K - 1, 0 ≤ 1 - s r * s (r + 1) := by
    intro r hr
    exact (paper10_thm1_5_unit_spin_domain_wall_subadditivity_and_nonnegativity
      (s r) (s (r + 1)) (s r) (hs r (by omega)) (hs (r + 1) (by omega)) (hs r (by omega))).1
  have hordered : ∀ n : ℕ, n < K → ∀ i ≤ n,
      1 - s i * s n ≤ ∑ r ∈ Finset.range n, (1 - s r * s (r + 1)) := by
    intro n
    induction n with
    | zero =>
        intro hn0 i hi
        have hi0 : i = 0 := by omega
        subst hi0
        simp only [Finset.range_zero, Finset.sum_empty]
        have h0 : s 0 * s 0 = 1 := by
          calc s 0 * s 0 = (s 0) ^ 2 := by ring
            _ = 1 := hs 0 hn0
        linarith
    | succ n ih =>
        intro hns i hi
        rcases eq_or_lt_of_le hi with rfl | hilt
        · have hz : 1 - s (n + 1) * s (n + 1) = 0 := by
            have hsq : s (n + 1) * s (n + 1) = 1 := by
              calc s (n + 1) * s (n + 1) = (s (n + 1)) ^ 2 := by ring
                _ = 1 := hs (n + 1) hns
            linarith
          rw [hz]
          refine Finset.sum_nonneg ?_
          intro r hr
          have hrm := Finset.mem_range.mp hr
          exact hstep_nn r (by omega)
        · have hih := ih (by omega) i (by omega)
          have htri := (paper10_thm1_5_unit_spin_domain_wall_subadditivity_and_nonnegativity
            (s i) (s n) (s (n + 1))
            (hs i (by omega)) (hs n (by omega)) (hs (n + 1) hns)).2
          rw [Finset.sum_range_succ]
          linarith
  have hsub_sum : ∀ n : ℕ, n ≤ K - 1 →
      ∑ r ∈ Finset.range n, (1 - s r * s (r + 1)) ≤
        ∑ r ∈ Finset.range (K - 1), (1 - s r * s (r + 1)) := by
    intro n hnk
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnk) ?_
    intro r hr _
    exact hstep_nn r (Finset.mem_range.mp hr)
  intro i hi j hj
  have hi_lt : i < K := Finset.mem_range.mp hi
  have hj_lt : j < K := Finset.mem_range.mp hj
  rcases le_total i j with hij | hji
  · exact le_trans (hordered j hj_lt i hij) (hsub_sum j (by omega))
  · rw [mul_comm (s i) (s j)]
    exact le_trans (hordered i hi_lt j hji) (hsub_sum i (by omega))

/--
Theorem 1.5(c): Discrete 1D shift-interval Poincare domain-wall inequality
`K^2 - (∑_{r < K} s_r)^2 ≤ 2 * K * (K - 1) * D_K` for all `K ≥ 1` and unit spins `(s r)^2 = 1`,
with tight equality at `K = 2` on opposite spins `(+1, -1)`.
-/
theorem paper10_thm1_5_discrete_1d_poincare_domain_wall_inequality
    (K : ℕ) (hK : 1 ≤ K) (s : ℕ → ℝ)
    (hs : ∀ r < K, (s r) ^ 2 = 1) :
    let D_K := ∑ r ∈ Finset.range (K - 1), (1 - s r * s (r + 1)) / 2
    ((K : ℝ) ^ 2 - (∑ r ∈ Finset.range K, s r) ^ 2 ≤
      2 * (K : ℝ) * ((K : ℝ) - 1) * D_K) ∧
    ((2 : ℝ) ^ 2 - (1 + (-1)) ^ 2 = 2 * 2 * (2 - 1) * ((1 - 1 * (-1)) / 2)) := by
  dsimp only
  set W_tot : ℝ := ∑ r ∈ Finset.range (K - 1), (1 - s r * s (r + 1))
  have h2D : 2 * (∑ r ∈ Finset.range (K - 1), (1 - s r * s (r + 1)) / 2) = W_tot := by
    dsimp only [W_tot]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hpair := paper10_thm1_5_all_pair_disagreement_bounded_by_chain_domain_walls K s hs
  have hrow : ∀ i ∈ Finset.range K,
      ∑ j ∈ Finset.range K, (1 - s i * s j) ≤ ((K : ℝ) - 1) * W_tot := by
    intro i hi
    have herase := (Finset.add_sum_erase (Finset.range K) (fun j => 1 - s i * s j) hi).symm
    have hdiag0 : 1 - s i * s i = 0 := by
      have hsq : s i * s i = 1 := by
        calc s i * s i = (s i) ^ 2 := by ring
          _ = 1 := hs i (Finset.mem_range.mp hi)
      linarith
    rw [herase, hdiag0, zero_add]
    have hoff : ∀ j ∈ (Finset.range K).erase i, 1 - s i * s j ≤ W_tot := by
      intro j hj
      exact hpair i hi j (Finset.mem_of_mem_erase hj)
    have hsum_le : ∑ j ∈ (Finset.range K).erase i, (1 - s i * s j) ≤
        ∑ _j ∈ (Finset.range K).erase i, W_tot := Finset.sum_le_sum hoff
    rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
    have hcard_nat : ((Finset.range K).erase i).card = K - 1 := by
      rw [Finset.card_erase_of_mem hi, Finset.card_range]
    have hcard_real : ((((Finset.range K).erase i).card : ℕ) : ℝ) = (K : ℝ) - 1 := by
      rw [hcard_nat, Nat.cast_sub hK, Nat.cast_one]
    rw [hcard_real] at hsum_le
    exact hsum_le
  have htot_le :
      ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, (1 - s i * s j) ≤
        (K : ℝ) * (((K : ℝ) - 1) * W_tot) := by
    calc ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, (1 - s i * s j)
        ≤ ∑ _i ∈ Finset.range K, ((K : ℝ) - 1) * W_tot := Finset.sum_le_sum hrow
      _ = (K : ℝ) * (((K : ℝ) - 1) * W_tot) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have htot_eq :
      ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, (1 - s i * s j) =
        (K : ℝ) ^ 2 - (∑ r ∈ Finset.range K, s r) ^ 2 := by
    have hinner : ∀ i ∈ Finset.range K,
        ∑ j ∈ Finset.range K, (1 - s i * s j) =
          (K : ℝ) - s i * (∑ j ∈ Finset.range K, s j) := by
      intro i _
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          mul_one, ← Finset.mul_sum]
    calc ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, (1 - s i * s j)
        = ∑ i ∈ Finset.range K, ((K : ℝ) - s i * (∑ j ∈ Finset.range K, s j)) :=
            Finset.sum_congr rfl hinner
      _ = (∑ _i ∈ Finset.range K, (K : ℝ)) -
            (∑ i ∈ Finset.range K, s i * (∑ j ∈ Finset.range K, s j)) := by
            rw [Finset.sum_sub_distrib]
      _ = (K : ℝ) * (K : ℝ) - (∑ i ∈ Finset.range K, s i) * (∑ j ∈ Finset.range K, s j) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul]
      _ = (K : ℝ) ^ 2 - (∑ r ∈ Finset.range K, s r) ^ 2 := by ring
  rw [htot_eq] at htot_le
  have hrhs_eq :
      (K : ℝ) * (((K : ℝ) - 1) * W_tot) =
        2 * (K : ℝ) * ((K : ℝ) - 1) *
          (∑ r ∈ Finset.range (K - 1), (1 - s r * s (r + 1)) / 2) := by
    rw [← h2D]
    ring
  exact ⟨by linarith, by norm_num⟩

/--
Theorem 1.5(d): Weighted rough-measure domain-wall energy lower bound
`K_r * (M_2 - V_K) ≤ 2 * (K_r - 1) * D_bar` over any `Finset`.
-/
theorem paper10_thm1_5_weighted_rough_measure_domain_wall_energy_floor
    {ι : Type*} (S : Finset ι) (w sK D : ι → ℝ) (K_r : ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hpt : ∀ i ∈ S, K_r * (1 - (sK i) ^ 2) ≤ 2 * (K_r - 1) * D i) :
    K_r * ((∑ i ∈ S, w i) - (∑ i ∈ S, w i * (sK i) ^ 2)) ≤
      2 * (K_r - 1) * (∑ i ∈ S, w i * D i) := by
  have h1 :
      ∑ i ∈ S, w i * (K_r * (1 - (sK i) ^ 2)) ≤
        ∑ i ∈ S, w i * (2 * (K_r - 1) * D i) := by
    refine Finset.sum_le_sum ?_
    intro i hi
    exact mul_le_mul_of_nonneg_left (hpt i hi) (hw i hi)
  have hlhs :
      ∑ i ∈ S, w i * (K_r * (1 - (sK i) ^ 2)) =
        K_r * ((∑ i ∈ S, w i) - (∑ i ∈ S, w i * (sK i) ^ 2)) := by
    calc ∑ i ∈ S, w i * (K_r * (1 - (sK i) ^ 2))
        = ∑ i ∈ S, (K_r * w i - K_r * (w i * (sK i) ^ 2)) :=
            Finset.sum_congr rfl (fun _ _ => by ring)
      _ = K_r * (∑ i ∈ S, w i) - K_r * (∑ i ∈ S, w i * (sK i) ^ 2) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = K_r * ((∑ i ∈ S, w i) - (∑ i ∈ S, w i * (sK i) ^ 2)) := by ring
  have hrhs :
      ∑ i ∈ S, w i * (2 * (K_r - 1) * D i) =
        2 * (K_r - 1) * (∑ i ∈ S, w i * D i) := by
    calc ∑ i ∈ S, w i * (2 * (K_r - 1) * D i)
        = ∑ i ∈ S, (2 * (K_r - 1)) * (w i * D i) :=
            Finset.sum_congr rfl (fun _ _ => by ring)
      _ = 2 * (K_r - 1) * (∑ i ∈ S, w i * D i) := by rw [← Finset.mul_sum]
  linarith

/--
Theorem 1.5(e): Window variance cap `V_K ≤ eps^2 * M_2` (`eps^2 < 1`, `K_r ≥ 2`) forces expected
domain-wall energy `D_bar > ((1 - eps^2) / 2) * M_2`, yielding `D_bar > (12 / 25) * M_2 = 48%`
whenever `0 ≤ eps ≤ 1 / 5`.
-/
theorem paper10_thm1_5_variance_cap_forces_twelve_twentyfifths_domain_walls
    (K_r M2 V_K D_bar eps : ℝ)
    (hK : 2 ≤ K_r) (hM2 : 0 < M2) (heps : eps ^ 2 < 1)
    (hcap : V_K ≤ eps ^ 2 * M2)
    (hpdw : K_r * (M2 - V_K) ≤ 2 * (K_r - 1) * D_bar) :
    (((1 - eps ^ 2) / 2) * M2 < D_bar) ∧
    (0 ≤ eps → eps ≤ 1 / 5 → (12 / 25) * M2 < D_bar) := by
  have hpos_gap : 0 < (1 - eps ^ 2) * M2 := mul_pos (by linarith) hM2
  have h1 : K_r * ((1 - eps ^ 2) * M2) ≤ K_r * (M2 - V_K) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h2 : (K_r - 1) * ((1 - eps ^ 2) * M2) < K_r * ((1 - eps ^ 2) * M2) := by linarith
  have h3 : (K_r - 1) * (((1 - eps ^ 2) / 2) * M2) < (K_r - 1) * D_bar := by linarith
  have hmain : ((1 - eps ^ 2) / 2) * M2 < D_bar := lt_of_mul_lt_mul_left h3 (by linarith)
  refine ⟨hmain, ?_⟩
  intro he0 he15
  have hsq : eps ^ 2 ≤ 1 / 25 := by
    calc eps ^ 2 = eps * eps := by ring
      _ ≤ (1 / 5) * (1 / 5) := mul_le_mul he15 he15 he0 (by norm_num)
      _ = 1 / 25 := by norm_num
  have heM : eps ^ 2 * M2 ≤ (1 / 25) * M2 :=
    mul_le_mul_of_nonneg_right hsq (le_of_lt hM2)
  linarith

/--
Theorem 1.5(f): Mixed-window discrete spectral gap: whenever a `K`-shift window contains at least
one opposite-spin pair `s i * s j = -1`, `(K : ℝ)^2 - (∑_{r < K} s r)^2 ≥ 4`.
-/
theorem paper10_thm1_5_mixed_window_discrete_spectral_gap_four
    (K : ℕ) (s : ℕ → ℝ)
    (hs : ∀ r < K, (s r) ^ 2 = 1)
    (i j : ℕ) (hi : i ∈ Finset.range K) (hj : j ∈ Finset.range K)
    (hopp : s i * s j = -1) :
    4 ≤ (K : ℝ) ^ 2 - (∑ r ∈ Finset.range K, s r) ^ 2 := by
  have hterm_nn : ∀ a ∈ Finset.range K, ∀ b ∈ Finset.range K, 0 ≤ 1 - s a * s b := by
    intro a ha b hb
    exact (paper10_thm1_5_unit_spin_domain_wall_subadditivity_and_nonnegativity
      (s a) (s b) (s a)
      (hs a (Finset.mem_range.mp ha))
      (hs b (Finset.mem_range.mp hb))
      (hs a (Finset.mem_range.mp ha))).1
  set R : ℕ → ℝ := fun a => ∑ b ∈ Finset.range K, (1 - s a * s b)
  have hR_nn : ∀ a ∈ Finset.range K, 0 ≤ R a := fun a ha => Finset.sum_nonneg (hterm_nn a ha)
  have hRi : 2 ≤ R i := by
    have h1 : 1 - s i * s j ≤ R i :=
      Finset.single_le_sum (fun b hb => hterm_nn i hi b hb) hj
    linarith
  have hRj : 2 ≤ R j := by
    have h1 : 1 - s j * s i ≤ R j :=
      Finset.single_le_sum (fun b hb => hterm_nn j hj b hb) hi
    have hsym : s j * s i = -1 := by rw [mul_comm, hopp]
    linarith
  have hne : j ≠ i := by
    intro hji
    subst hji
    have hsq : s j * s j = 1 := by
      calc s j * s j = (s j) ^ 2 := by ring
        _ = 1 := hs j (Finset.mem_range.mp hj)
    linarith
  have hj_erase : j ∈ (Finset.range K).erase i := Finset.mem_erase.mpr ⟨hne, hj⟩
  have herase_le : R j ≤ ∑ a ∈ (Finset.range K).erase i, R a :=
    Finset.single_le_sum (fun a ha => hR_nn a (Finset.mem_of_mem_erase ha)) hj_erase
  have hsplit : R i + ∑ a ∈ (Finset.range K).erase i, R a = ∑ a ∈ Finset.range K, R a :=
    Finset.add_sum_erase (Finset.range K) R hi
  have htot_eq :
      ∑ a ∈ Finset.range K, R a = (K : ℝ) ^ 2 - (∑ r ∈ Finset.range K, s r) ^ 2 := by
    have hinner : ∀ a ∈ Finset.range K,
        R a = (K : ℝ) - s a * (∑ b ∈ Finset.range K, s b) := by
      intro a _
      dsimp only [R]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          mul_one, ← Finset.mul_sum]
    calc ∑ a ∈ Finset.range K, R a
        = ∑ a ∈ Finset.range K, ((K : ℝ) - s a * (∑ b ∈ Finset.range K, s b)) :=
            Finset.sum_congr rfl hinner
      _ = (∑ _a ∈ Finset.range K, (K : ℝ)) -
            (∑ a ∈ Finset.range K, s a * (∑ b ∈ Finset.range K, s b)) := by
            rw [Finset.sum_sub_distrib]
      _ = (K : ℝ) * (K : ℝ) - (∑ a ∈ Finset.range K, s a) * (∑ b ∈ Finset.range K, s b) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul]
      _ = (K : ℝ) ^ 2 - (∑ r ∈ Finset.range K, s r) ^ 2 := by ring
  linarith

/--
Theorem 1.5(g): Weighted Markov frozen-window upper bound `M_frz ≤ V_K`, non-frozen mixed-window
lower bound `M_2 - V_K ≤ M_mix`, and weighted two-event Bonferroni intersection bound.
-/
theorem paper10_thm1_5_weighted_markov_nonfrozen_window_theorem
    {ι : Type*} (S : Finset ι) (w sK frz A B J : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hfrz : ∀ i ∈ S, frz i ≤ (sK i) ^ 2)
    (hbonf : ∀ i ∈ S, A i + B i - 1 ≤ J i) :
    (∑ i ∈ S, w i * frz i ≤ ∑ i ∈ S, w i * (sK i) ^ 2) ∧
    ((∑ i ∈ S, w i) - (∑ i ∈ S, w i * (sK i) ^ 2) ≤ ∑ i ∈ S, w i * (1 - frz i)) ∧
    ((∑ i ∈ S, w i * A i) + (∑ i ∈ S, w i * B i) - (∑ i ∈ S, w i) ≤ ∑ i ∈ S, w i * J i) := by
  have h1 : ∑ i ∈ S, w i * frz i ≤ ∑ i ∈ S, w i * (sK i) ^ 2 :=
    Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hfrz i hi) (hw i hi))
  have hpart :
      ∑ i ∈ S, w i * (1 - frz i) = (∑ i ∈ S, w i) - (∑ i ∈ S, w i * frz i) := by
    calc ∑ i ∈ S, w i * (1 - frz i)
        = ∑ i ∈ S, (w i - w i * frz i) := Finset.sum_congr rfl (fun _ _ => by ring)
      _ = (∑ i ∈ S, w i) - (∑ i ∈ S, w i * frz i) := by rw [Finset.sum_sub_distrib]
  have hb1 : ∑ i ∈ S, w i * (A i + B i - 1) ≤ ∑ i ∈ S, w i * J i :=
    Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hbonf i hi) (hw i hi))
  have hb2 :
      ∑ i ∈ S, w i * (A i + B i - 1) =
        (∑ i ∈ S, w i * A i) + (∑ i ∈ S, w i * B i) - (∑ i ∈ S, w i) := by
    calc ∑ i ∈ S, w i * (A i + B i - 1)
        = ∑ i ∈ S, ((w i * A i + w i * B i) - w i) := Finset.sum_congr rfl (fun _ _ => by ring)
      _ = (∑ i ∈ S, (w i * A i + w i * B i)) - (∑ i ∈ S, w i) := by rw [Finset.sum_sub_distrib]
      _ = (∑ i ∈ S, w i * A i) + (∑ i ∈ S, w i * B i) - (∑ i ∈ S, w i) := by
            rw [Finset.sum_add_distrib]
  exact ⟨h1, by linarith, by linarith⟩

/--
Theorem 1.5(h): Variance cap `V_K ≤ eps^2 * M_2` forces `(1 - eps^2) * M_2 ≤ M_mix` (`≥ 24 / 25 = 96%`
at `eps ≤ 1 / 5`) and `(4 / 5 - eps^2) * M_2 < M_joint` (`> 19 / 25 = 76%` base-negative mixed
joint core at `eps ≤ 1 / 5`).
-/
theorem paper10_thm1_5_nonfrozen_ninety_six_and_joint_seventy_six_percent_core
    (M2 V_K M_mix M_neg M_joint eps : ℝ)
    (hM2 : 0 < M2)
    (hcap : V_K ≤ eps ^ 2 * M2)
    (hmarkov : M2 - V_K ≤ M_mix)
    (hneg : (4 / 5) * M2 < M_neg)
    (hbonf : M_neg + M_mix - M2 ≤ M_joint) :
    ((1 - eps ^ 2) * M2 ≤ M_mix ∧ (4 / 5 - eps ^ 2) * M2 < M_joint) ∧
    (0 ≤ eps → eps ≤ 1 / 5 → (24 / 25) * M2 ≤ M_mix ∧ (19 / 25) * M2 < M_joint) := by
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  intro he0 he15
  have hsq : eps ^ 2 ≤ 1 / 25 := by
    calc eps ^ 2 = eps * eps := by ring
      _ ≤ (1 / 5) * (1 / 5) := mul_le_mul he15 he15 he0 (by norm_num)
      _ = 1 / 25 := by norm_num
  have heM : eps ^ 2 * M2 ≤ (1 / 25) * M2 :=
    mul_le_mul_of_nonneg_right hsq (le_of_lt hM2)
  exact ⟨by linarith, by linarith⟩

/--
Theorem 1.5(i): Sub-`4 / 5` variance `V_K ≤ (4 / 5) * M_2` forbids simultaneous parity freeze on
the base-negative support (`¬ (M_neg ≤ M_frz)`), together with the parameter-free all-`X` dichotomy
`(9 / 25) * M_2 < V_K ∨ ((16 / 25) * M_2 ≤ M_mix ∧ (11 / 25) * M_2 < M_joint)`.
-/
theorem paper10_thm1_5_parity_freeze_impossibility_and_parameter_free_dichotomy
    (M2 V_K M_mix M_neg M_frz M_joint : ℝ)
    (_hM2 : 0 < M2)
    (hmarkov_frz : M_frz ≤ V_K)
    (hmarkov_mix : M2 - V_K ≤ M_mix)
    (hneg : (4 / 5) * M2 < M_neg)
    (hbonf : M_neg + M_mix - M2 ≤ M_joint) :
    (V_K ≤ (4 / 5) * M2 → ¬ (M_neg ≤ M_frz)) ∧
    (((9 / 25) * M2 < V_K) ∨ ((16 / 25) * M2 ≤ M_mix ∧ (11 / 25) * M2 < M_joint)) := by
  refine ⟨fun hvk hbad => by linarith, ?_⟩
  rcases lt_or_le ((9 / 25) * M2) V_K with hhi | hlo
  · exact Or.inl hhi
  · exact Or.inr ⟨by linarith, by linarith⟩

-- ============================================================================
-- Theorem 1.6: Multi-Scale Block Renormalization & Long-Range Covariance
-- ============================================================================

/--
Theorem 1.6(a): Exact finite-block double-sum variance-drop identity
`2 * (B * ∑_{b < B} s_b^2 - (∑_{b < B} s_b)^2) = ∑_{b1 < B} ∑_{b2 < B} (s_{b1} - s_{b2})^2 ≥ 0`
and Cauchy-Schwarz block bound `(∑_{b < B} s_b)^2 ≤ B * ∑_{b < B} s_b^2`.
-/
theorem paper10_thm1_6_exact_double_sum_block_variance_drop_identity
    (B : ℕ) (sb : ℕ → ℝ) :
    (2 * ((B : ℝ) * (∑ b ∈ Finset.range B, (sb b) ^ 2) - (∑ b ∈ Finset.range B, sb b) ^ 2) =
      ∑ b1 ∈ Finset.range B, ∑ b2 ∈ Finset.range B, (sb b1 - sb b2) ^ 2) ∧
    (0 ≤ ∑ b1 ∈ Finset.range B, ∑ b2 ∈ Finset.range B, (sb b1 - sb b2) ^ 2) ∧
    ((∑ b ∈ Finset.range B, sb b) ^ 2 ≤ (B : ℝ) * (∑ b ∈ Finset.range B, (sb b) ^ 2)) := by
  set S1 : ℝ := ∑ b ∈ Finset.range B, sb b
  set S2 : ℝ := ∑ b ∈ Finset.range B, (sb b) ^ 2
  have hinner : ∀ b1 ∈ Finset.range B,
      ∑ b2 ∈ Finset.range B, (sb b1 - sb b2) ^ 2 =
        (B : ℝ) * (sb b1) ^ 2 - 2 * sb b1 * S1 + S2 := by
    intro b1 _
    calc ∑ b2 ∈ Finset.range B, (sb b1 - sb b2) ^ 2
        = ∑ b2 ∈ Finset.range B, (((sb b1) ^ 2 - 2 * sb b1 * sb b2) + (sb b2) ^ 2) :=
            Finset.sum_congr rfl (fun _ _ => by ring)
      _ = (∑ b2 ∈ Finset.range B, ((sb b1) ^ 2 - 2 * sb b1 * sb b2)) + S2 := by
            rw [Finset.sum_add_distrib]
      _ = (∑ _b2 ∈ Finset.range B, (sb b1) ^ 2) -
            (∑ b2 ∈ Finset.range B, (2 * sb b1) * sb b2) + S2 := by
            rw [Finset.sum_sub_distrib]
      _ = (B : ℝ) * (sb b1) ^ 2 - 2 * sb b1 * S1 + S2 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
  have hdbl :
      ∑ b1 ∈ Finset.range B, ∑ b2 ∈ Finset.range B, (sb b1 - sb b2) ^ 2 =
        2 * ((B : ℝ) * S2 - S1 ^ 2) := by
    calc ∑ b1 ∈ Finset.range B, ∑ b2 ∈ Finset.range B, (sb b1 - sb b2) ^ 2
        = ∑ b1 ∈ Finset.range B, (((B : ℝ) * (sb b1) ^ 2 - (sb b1 * (2 * S1))) + S2) := by
            refine Finset.sum_congr rfl ?_
            intro b1 hb1
            rw [hinner b1 hb1]
            ring
      _ = (∑ b1 ∈ Finset.range B, ((B : ℝ) * (sb b1) ^ 2 - (sb b1 * (2 * S1)))) +
            (∑ _b1 ∈ Finset.range B, S2) := by
            rw [Finset.sum_add_distrib]
      _ = (B : ℝ) * S2 - S1 * (2 * S1) + (B : ℝ) * S2 := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
                Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = 2 * ((B : ℝ) * S2 - S1 ^ 2) := by ring
  have hnn : 0 ≤ ∑ b1 ∈ Finset.range B, ∑ b2 ∈ Finset.range B, (sb b1 - sb b2) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  exact ⟨hdbl.symm, hnn, by linarith⟩

/--
Theorem 1.6(b): Weighted rough-measure multi-scale variance monotonicity
`B_r * V_{B * K} ≤ ∑_{b < B} V_{b, K}` and uniform scale monotonicity `V_{B * K} ≤ V_K`.
-/
theorem paper10_thm1_6_weighted_multiscale_variance_monotonicity
    {ι : Type*} (S : Finset ι) (w V_sum sBK_sq : ι → ℝ) (B_r V_BK V_K : ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hpt : ∀ i ∈ S, B_r * sBK_sq i ≤ V_sum i) :
    (B_r * (∑ i ∈ S, w i * sBK_sq i) ≤ ∑ i ∈ S, w i * V_sum i) ∧
    (0 < B_r → V_BK = ∑ i ∈ S, w i * sBK_sq i →
      ∑ i ∈ S, w i * V_sum i ≤ B_r * V_K → V_BK ≤ V_K) := by
  have h1 :
      ∑ i ∈ S, w i * (B_r * sBK_sq i) ≤ ∑ i ∈ S, w i * V_sum i :=
    Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hpt i hi) (hw i hi))
  have hlhs :
      ∑ i ∈ S, w i * (B_r * sBK_sq i) = B_r * (∑ i ∈ S, w i * sBK_sq i) := by
    calc ∑ i ∈ S, w i * (B_r * sBK_sq i)
        = ∑ i ∈ S, B_r * (w i * sBK_sq i) := Finset.sum_congr rfl (fun _ _ => by ring)
      _ = B_r * (∑ i ∈ S, w i * sBK_sq i) := by rw [← Finset.mul_sum]
  have hmain : B_r * (∑ i ∈ S, w i * sBK_sq i) ≤ ∑ i ∈ S, w i * V_sum i := by linarith
  refine ⟨hmain, ?_⟩
  intro hB hVBK hub
  rw [← hVBK] at hmain
  have hle : B_r * V_BK ≤ B_r * V_K := le_trans hmain hub
  exact le_of_mul_le_mul_left hle hB

/--
Theorem 1.6(c): Two-block exact variance-drop and inter-block covariance identities: for
`s2 = (s0 + s1) / 2`, `(s0^2 + s1^2) / 2 - s2^2 = (s0 - s1)^2 / 4` and
`2 * s2^2 - (s0^2 + s1^2) / 2 = s0 * s1`.
-/
theorem paper10_thm1_6_two_block_variance_drop_and_covariance_identities
    (s0 s1 : ℝ) :
    let s2 := (s0 + s1) / 2
    ((s0 ^ 2 + s1 ^ 2) / 2 - s2 ^ 2 = (s0 - s1) ^ 2 / 4) ∧
    (2 * s2 ^ 2 - (s0 ^ 2 + s1 ^ 2) / 2 = s0 * s1) := by
  dsimp only
  exact ⟨by ring, by ring⟩

/--
Theorem 1.6(d): Anti-parity two-block oscillation trap `D_osc < (64 / 25) * M_2` and `B = 3`
inter-block total covariance floor `C_tot3 > (3 / 25) * M_2`.
-/
theorem paper10_thm1_6_antiparity_two_block_oscillation_trap_and_b3_covariance_floor
    (M2 V_2K V_0 V_1 D_osc V_3K V_sum3 C_tot3 : ℝ)
    (_hM2 : 0 < M2) :
    ((9 / 25) * M2 < V_2K → V_0 ≤ M2 → V_1 ≤ M2 →
      (V_0 + V_1) / 2 - V_2K = D_osc / 4 → D_osc < (64 / 25) * M2) ∧
    ((9 / 25) * M2 < V_3K → V_sum3 ≤ 3 * M2 →
      9 * V_3K = V_sum3 + 2 * C_tot3 → (3 / 25) * M2 < C_tot3) := by
  exact ⟨fun _ _ _ _ => by linarith, fun _ _ _ => by linarith⟩

/--
Theorem 1.6(e): Anti-parity `B = 25` (`300` unordered distinct block pairs, `600` ordered pairs)
long-range inter-block average covariance floor `C_avg25 > (1 / 3) * M_2`.
-/
theorem paper10_thm1_6_antiparity_b25_three_hundred_pair_long_range_covariance_floor
    (M2 V_25K V_sum25 C_avg25 : ℝ)
    (_hM2 : 0 < M2)
    (hv : (9 / 25) * M2 < V_25K)
    (hsum : V_sum25 ≤ 25 * M2)
    (hdecomp : 625 * V_25K = V_sum25 + 600 * C_avg25) :
    (25 * 24 / 2 = (300 : ℕ)) ∧ ((1 / 3) * M2 < C_avg25) := by
  exact ⟨by norm_num, by linarith⟩

/--
Theorem 1.6(f): Coarse-to-fine renormalization propagation dichotomy: whenever `V_K - V_BK = D_drop`
and `V_BK ≤ eps2 * M_2`, for every threshold `delta : ℝ`, either fine-scale variance decays below
`delta * M_2` or inter-block decorrelation drop exceeds `(delta - eps2) * M_2`.
-/
theorem paper10_thm1_6_coarse_to_fine_renormalization_dichotomy
    (M2 V_K V_BK D_drop eps2 delta : ℝ)
    (hdrop : V_K - V_BK = D_drop)
    (hcoarse : V_BK ≤ eps2 * M2) :
    (V_K ≤ delta * M2) ∨ ((delta - eps2) * M2 < D_drop) := by
  rcases le_or_lt V_K (delta * M2) with hfine | hhi
  · exact Or.inl hfine
  · exact Or.inr (by linarith)

/--
Theorem 1.6(g): Concrete three-block renormalization witness `sb = (1, 1 / 3, -1 / 3)` verifying
exact variance drop `8 / 3`.
-/
theorem paper10_thm1_6_three_block_eight_thirds_variance_drop_witness :
    ((3 : ℝ) * (1 ^ 2 + (1 / 3) ^ 2 + (-1 / 3) ^ 2) - (1 + 1 / 3 + (-1 / 3)) ^ 2 = 8 / 3) ∧
    (((1 : ℝ) - 1 / 3) ^ 2 + (1 - (-1 / 3)) ^ 2 + (1 / 3 - (-1 / 3)) ^ 2 = 8 / 3) := by
  exact ⟨by norm_num, by norm_num⟩

end GoldbachZfcReduction
