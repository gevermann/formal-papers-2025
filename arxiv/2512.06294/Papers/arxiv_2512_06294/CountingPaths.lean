module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Badolle, Arthur Theuer, Zhou Fang,
   Ankit Gupta, Mustafa Khammash, "Interpretable Neural Approximation of Stochastic Reaction
   Dynamics with Guaranteed Reliability", arXiv:2512.06294 (v1),
   https://arxiv.org/abs/2512.06294. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_06294.ReactionProcess

/-!
# Counting Path Finiteness and Piecewise-Constant Reaction Partitions

Finite-jump structure of monotone right-continuous `ℝ → ℕ` counting paths, Stieltjes counting and
compensated integral algebra, and piecewise-constant trajectory partitions for orderly Random Time
Change (RTC) jump paths under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_06294.countingIntegralLeft`, `compensatedIntegralLeft`: strictly-prior
  counting and compensated integrals over `(a, t)`.
* `Papers.arxiv_2512_06294.finite_jumpSet_Ioc`, `eq_of_no_jumps_Ioc`, `countingIntegral_one`:
  finiteness of jump sets, constancy on jump-free intervals, and Stieltjes telescoping for
  monotone right-continuous `ℝ → ℕ` paths.
* `Papers.arxiv_2512_06294.IsReactionTrajectoryOn.piecewise_constant_partition`: finite strictly
  increasing partition of `[a, b]` into jump-free half-open intervals `[t_j, t_{j+1})`.
* `Papers.arxiv_2512_06294.IsReactionTrajectoryOn.intervalIntegrable_comp_state`: preservation
  of interval integrability along piecewise-constant RTC trajectories.

## Source correspondence

* `main_out.tex` (`arXiv:2512.06294v1`):
  Equations (`eq:reaction_count_process`), (`eq:rtc`), and (`eq:compensated_poisson`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_06294

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators

/-! ### 1. Monotone Right-Continuous `ℝ → ℕ` Counting Path API -/

section CountingPathAPI

/-- Strict-left pathwise Stieltjes counting integral `∫_{(a, t)} Φ(u) dC(u)` over `(a, t)`. -/
noncomputable def countingIntegralLeft (C : ℝ → ℕ) (Φ : ℝ → ℝ) (a t : ℝ) : ℝ :=
  ∑ᶠ u : ℝ, (Set.Ioo a t).indicator (fun r ↦ (countingJump C r : ℝ) * Φ r) u

theorem countingIntegralLeft_def (C : ℝ → ℕ) (Φ : ℝ → ℝ) (a t : ℝ) :
    countingIntegralLeft C Φ a t =
      ∑ᶠ u : ℝ, (Set.Ioo a t).indicator (fun r ↦ (countingJump C r : ℝ) * Φ r) u := by rfl

@[simp]
theorem countingIntegralLeft_apply (C : ℝ → ℕ) (Φ : ℝ → ℝ) (a t : ℝ) :
    countingIntegralLeft C Φ a t =
      ∑ᶠ u : ℝ, (Set.Ioo a t).indicator (fun r ↦ (countingJump C r : ℝ) * Φ r) u := by rfl

/-- Strict-left pathwise compensated counting integral `∫_{(a, t)} Φ(u) dC̃(u)`. -/
noncomputable def compensatedIntegralLeft (C : ℝ → ℕ) (lam Φ : ℝ → ℝ) (a t : ℝ) : ℝ :=
  countingIntegralLeft C Φ a t - ∫ s in a..t, lam s * Φ s

theorem compensatedIntegralLeft_def (C : ℝ → ℕ) (lam Φ : ℝ → ℝ) (a t : ℝ) :
    compensatedIntegralLeft C lam Φ a t =
      countingIntegralLeft C Φ a t - ∫ s in a..t, lam s * Φ s := by rfl

@[simp]
theorem compensatedIntegralLeft_apply (C : ℝ → ℕ) (lam Φ : ℝ → ℝ) (a t : ℝ) :
    compensatedIntegralLeft C lam Φ a t =
      countingIntegralLeft C Φ a t - ∫ s in a..t, lam s * Φ s := by rfl

/-- Left limit `leftCount C s` of a monotone `ℝ → ℕ` path never exceeds `C s`. -/
theorem leftCount_le {C : ℝ → ℕ} (hmono : Monotone C) (s : ℝ) :
    leftCount C s ≤ C s := by
  rw [leftCount_def]
  exact csSup_le ⟨C (s - 1), s - 1, sub_lt_self s zero_lt_one, rfl⟩
    (by rintro _ ⟨u, hu, rfl⟩; exact hmono hu.le)

/-- Value `C u` at any strictly prior time `u < s` is bounded above by `leftCount C s`. -/
theorem le_leftCount_of_lt {C : ℝ → ℕ} (hmono : Monotone C) {u s : ℝ} (h : u < s) :
    C u ≤ leftCount C s := by
  rw [leftCount_def]
  exact le_csSup ⟨C s, by rintro _ ⟨v, hv, rfl⟩; exact hmono hv.le⟩ ⟨u, h, rfl⟩

/-- Every monotone `ℝ → ℕ` path is locally constant on some nonempty left-neighborhood `(s - δ, s)`,
attaining `leftCount C s`. -/
theorem exists_Ioo_eq_leftCount {C : ℝ → ℕ} (hmono : Monotone C) (s : ℝ) :
    ∃ δ > 0, ∀ u ∈ Set.Ioo (s - δ) s, C u = leftCount C s := by
  have hne : (C '' Set.Iio s).Nonempty := ⟨C (s - 1), s - 1, sub_lt_self s zero_lt_one, rfl⟩
  have hbdd : BddAbove (C '' Set.Iio s) := ⟨C s, by rintro _ ⟨u, hu, rfl⟩; exact hmono hu.le⟩
  obtain ⟨u₀, hu₀, hCu₀⟩ := Nat.sSup_mem hne hbdd
  rw [← leftCount_def] at hCu₀
  refine ⟨s - u₀, sub_pos.mpr hu₀, fun u hu ↦ le_antisymm (le_leftCount_of_lt hmono hu.2) ?_⟩
  have hu₀u : u₀ ≤ u := by linarith [hu.1]
  exact hCu₀ ▸ hmono hu₀u

/-- Rational supremum representation of `leftCount C s` in `ℕ∞` (yielding measurability of
`leftCount` from countable rational evaluations). -/
theorem leftCount_eq_iSup_rat {C : ℝ → ℕ} (hmono : Monotone C) (s : ℝ) :
    (leftCount C s : ℕ∞) = ⨆ q : ℚ, if (q : ℝ) < s then (C q : ℕ∞) else 0 := by
  apply le_antisymm
  · obtain ⟨δ, hδ, hconst⟩ := exists_Ioo_eq_leftCount hmono s
    obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (sub_lt_self s hδ)
    have hCq : C q = leftCount C s := hconst q ⟨hq₁, hq₂⟩
    refine le_trans ?_ (le_iSup (fun q : ℚ ↦ if (q : ℝ) < s then (C q : ℕ∞) else 0) q)
    simp [hq₂, hCq]
  · refine iSup_le fun q ↦ ?_
    split_ifs with hq
    · exact Nat.cast_le.mpr (le_leftCount_of_lt hmono hq)
    · exact bot_le

private theorem sum_countingJump_le_of_subset_Ioc {C : ℝ → ℕ} (hmono : Monotone C) (a : ℝ) :
    ∀ (n : ℕ) (b : ℝ) (F : Finset ℝ), F.card = n → (∀ s ∈ F, s ∈ Set.Ioc a b) →
      ∑ s ∈ F, countingJump C s ≤ C b - C a
  | 0, _, F, hcard, _ => by
      rw [Finset.card_eq_zero.mp hcard]
      simp
  | n + 1, b, F, hcard, hF => by
      classical
      have hne : F.Nonempty := Finset.card_pos.mp (by omega)
      let m := F.max' hne
      have hm_mem : m ∈ F := Finset.max'_mem F hne
      have hm_Ioc : m ∈ Set.Ioc a b := hF m hm_mem
      have hcard' : (F.erase m).card = n := by
        rw [Finset.card_erase_of_mem hm_mem, hcard]
        omega
      rw [← Finset.add_sum_erase F _ hm_mem]
      have hmlc : leftCount C m ≤ C m := leftCount_le hmono m
      have hmb : C m ≤ C b := hmono hm_Ioc.2
      by_cases hF' : (F.erase m).Nonempty
      · let m' := (F.erase m).max' hF'
        have hm'_mem : m' ∈ F.erase m := Finset.max'_mem (F.erase m) hF'
        have hm'_lt : m' < m :=
          lt_of_le_of_ne (Finset.le_max' F m' (Finset.mem_of_mem_erase hm'_mem))
            (Finset.ne_of_mem_erase hm'_mem)
        have hm'_Ioc : m' ∈ Set.Ioc a b := hF m' (Finset.mem_of_mem_erase hm'_mem)
        have hsub : ∀ s ∈ F.erase m, s ∈ Set.Ioc a m' := fun s hs ↦
          ⟨(hF s (Finset.mem_of_mem_erase hs)).1, Finset.le_max' (F.erase m) s hs⟩
        have hih := sum_countingJump_le_of_subset_Ioc hmono a n m' (F.erase m) hcard' hsub
        have ham' : C a ≤ C m' := hmono hm'_Ioc.1.le
        have hm'lc : C m' ≤ leftCount C m := le_leftCount_of_lt hmono hm'_lt
        rw [countingJump_apply]
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hF', Finset.sum_empty, add_zero, countingJump_apply]
        have halc : C a ≤ leftCount C m := le_leftCount_of_lt hmono hm_Ioc.1
        omega

/-- A monotone `ℝ → ℕ` path has only finitely many jump times in any bounded interval `(a, b]`. -/
theorem finite_jumpSet_Ioc {C : ℝ → ℕ} (hmono : Monotone C) (a b : ℝ) :
    {s ∈ Set.Ioc a b | 0 < countingJump C s}.Finite := by
  by_contra hinf
  obtain ⟨F, hFsub, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf (C b - C a + 1)
  have hle : F.card ≤ ∑ s ∈ F, countingJump C s := by
    simpa only [Finset.card_eq_sum_ones] using
      Finset.sum_le_sum fun s hs ↦ Nat.succ_le_of_lt (hFsub hs).2
  have hsum := sum_countingJump_le_of_subset_Ioc hmono a F.card b F rfl fun s hs ↦ (hFsub hs).1
  omega

/-- A monotone `ℝ → ℕ` path has only finitely many jump times in any open interval `(a, b)`. -/
theorem finite_jumpSet_Ioo {C : ℝ → ℕ} (hmono : Monotone C) (a b : ℝ) :
    {s ∈ Set.Ioo a b | 0 < countingJump C s}.Finite := by
  refine (finite_jumpSet_Ioc hmono a b).subset ?_
  intro s hs
  exact ⟨⟨hs.1.1, hs.1.2.le⟩, hs.2⟩

/-- A monotone right-continuous `ℝ → ℕ` path with zero jumps on `(a, b]` is constant on `[a, b]`. -/
theorem eq_of_no_jumps_Ioc {C : ℝ → ℕ} (hmono : Monotone C)
    (hrc : ∀ s, ∃ δ > 0, ∀ u, s ≤ u → u < s + δ → C u = C s) {a b : ℝ}
    (hno : ∀ s ∈ Set.Ioc a b, countingJump C s = 0) :
    ∀ u ∈ Set.Icc a b, C u = C a := by
  intro u₀ hu₀
  by_contra hne
  let S : Set ℝ := {u ∈ Set.Icc a b | C u ≠ C a}
  have hSne : S.Nonempty := ⟨u₀, hu₀, hne⟩
  have hSbdd : BddBelow S := ⟨a, fun u hu ↦ hu.1.1⟩
  let s := sInf S
  have has : a ≤ s := le_csInf hSne fun u hu ↦ hu.1.1
  have hsb : s ≤ b := (csInf_le hSbdd ⟨hu₀, hne⟩).trans hu₀.2
  have hCs : C s = C a := by
    rcases has.eq_or_lt with has_eq | has_lt
    · rw [← has_eq]
    · have hj : countingJump C s = 0 := hno s ⟨has_lt, hsb⟩
      have hlc_le : leftCount C s ≤ C a := by
        rw [leftCount_def]
        refine csSup_le ⟨C (s - 1), s - 1, sub_lt_self s zero_lt_one, rfl⟩ ?_
        rintro _ ⟨v, hv, rfl⟩
        rcases le_or_gt v a with hva | hav
        · exact hmono hva
        · have hv_not : v ∉ S := fun hvS ↦ not_lt_of_ge (csInf_le hSbdd hvS) hv
          have hv_eq : C v = C a := by
            by_contra hvne
            exact hv_not ⟨⟨hav.le, hv.le.trans hsb⟩, hvne⟩
          exact hv_eq.le
      have hca_le : C a ≤ leftCount C s := le_leftCount_of_lt hmono has_lt
      have hcs_le : leftCount C s ≤ C s := leftCount_le hmono s
      rw [countingJump_apply] at hj
      omega
  obtain ⟨δ, hδ, hrc_s⟩ := hrc s
  obtain ⟨u, huS, hu_lt⟩ := exists_lt_of_csInf_lt hSne (lt_add_of_pos_right s hδ)
  exact huS.2 (by rw [hrc_s u (csInf_le hSbdd huS) hu_lt, hCs])

/-- A monotone right-continuous `ℝ → ℕ` path with zero jumps on `(a, b)` is constant on `[a, b)`. -/
theorem eq_of_no_jumps_Ico {C : ℝ → ℕ} (hmono : Monotone C)
    (hrc : ∀ s, ∃ δ > 0, ∀ u, s ≤ u → u < s + δ → C u = C s) {a b : ℝ}
    (hno : ∀ s ∈ Set.Ioo a b, countingJump C s = 0) :
    ∀ u ∈ Set.Ico a b, C u = C a := fun u hu ↦
  eq_of_no_jumps_Ioc hmono hrc (fun s hs ↦ hno s ⟨hs.1, hs.2.trans_lt hu.2⟩)
    u ⟨hu.1, le_rfl⟩

/-- Left limit at `b` equals `C a` when no jump occurs in `(a, b)`. -/
theorem leftCount_eq_of_no_jumps_Ioo {C : ℝ → ℕ} (hmono : Monotone C)
    (hrc : ∀ s, ∃ δ > 0, ∀ u, s ≤ u → u < s + δ → C u = C s) {a b : ℝ} (hab : a < b)
    (hno : ∀ s ∈ Set.Ioo a b, countingJump C s = 0) :
    leftCount C b = C a := by
  apply le_antisymm
  · rw [leftCount_def]
    refine csSup_le ⟨C (b - 1), b - 1, sub_lt_self b zero_lt_one, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    rcases le_or_gt u a with hua | hau
    · exact hmono hua
    · exact (eq_of_no_jumps_Ico hmono hrc hno u ⟨hau.le, hu⟩).le
  · exact le_leftCount_of_lt hmono hab

/-- Finite-sum representation of `countingIntegral` over the jump times in `(a, b]`. -/
theorem countingIntegral_eq_sum_toFinset {C : ℝ → ℕ} (hmono : Monotone C)
    (Φ : ℝ → ℝ) (a b : ℝ) :
    countingIntegral C Φ a b =
      ∑ s ∈ (finite_jumpSet_Ioc hmono a b).toFinset, (countingJump C s : ℝ) * Φ s := by
  rw [countingIntegral_apply, finsum_eq_sum_of_support_subset _ (s :=
    (finite_jumpSet_Ioc hmono a b).toFinset)]
  · refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Set.Finite.mem_toFinset] at hs
    exact Set.indicator_of_mem hs.1 _
  · intro s hs
    rw [Function.mem_support] at hs
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    by_cases hsI : s ∈ Set.Ioc a b
    · rw [Set.indicator_of_mem hsI] at hs
      refine ⟨hsI, Nat.pos_of_ne_zero fun hz ↦ hs ?_⟩
      rw [hz]
      simp
    · exact (hs (Set.indicator_of_notMem hsI _)).elim

/-- Finite-sum representation of `countingIntegralLeft` over the jump times in `(a, b)`. -/
theorem countingIntegralLeft_eq_sum_toFinset {C : ℝ → ℕ} (hmono : Monotone C)
    (Φ : ℝ → ℝ) (a b : ℝ) :
    countingIntegralLeft C Φ a b =
      ∑ s ∈ (finite_jumpSet_Ioo hmono a b).toFinset, (countingJump C s : ℝ) * Φ s := by
  rw [countingIntegralLeft_apply, finsum_eq_sum_of_support_subset _ (s :=
    (finite_jumpSet_Ioo hmono a b).toFinset)]
  · refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Set.Finite.mem_toFinset] at hs
    exact Set.indicator_of_mem hs.1 _
  · intro s hs
    rw [Function.mem_support] at hs
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    by_cases hsI : s ∈ Set.Ioo a b
    · rw [Set.indicator_of_mem hsI] at hs
      refine ⟨hsI, Nat.pos_of_ne_zero fun hz ↦ hs ?_⟩
      rw [hz]
      simp
    · exact (hs (Set.indicator_of_notMem hsI _)).elim

/-- `countingIntegral` vanishes on degenerate intervals `b ≤ a`. -/
theorem countingIntegral_eq_zero_of_ge {C : ℝ → ℕ} {Φ : ℝ → ℝ} {a b : ℝ} (hab : b ≤ a) :
    countingIntegral C Φ a b = 0 := by
  rw [countingIntegral_apply, Set.Ioc_eq_empty (not_lt_of_ge hab)]
  simp

/-- `countingIntegralLeft` vanishes on degenerate intervals `b ≤ a`. -/
theorem countingIntegralLeft_eq_zero_of_ge {C : ℝ → ℕ} {Φ : ℝ → ℝ} {a b : ℝ} (hab : b ≤ a) :
    countingIntegralLeft C Φ a b = 0 := by
  rw [countingIntegralLeft_apply, Set.Ioo_eq_empty (not_lt_of_ge hab)]
  simp

/-- Linearity of `countingIntegral` under addition of integrands. -/
theorem countingIntegral_add {C : ℝ → ℕ} (hmono : Monotone C) (Φ Ψ : ℝ → ℝ) (a b : ℝ) :
    countingIntegral C (fun s ↦ Φ s + Ψ s) a b =
      countingIntegral C Φ a b + countingIntegral C Ψ a b := by
  simp only [countingIntegral_eq_sum_toFinset hmono, mul_add, Finset.sum_add_distrib]

/-- Linearity of `countingIntegral` under subtraction of integrands. -/
theorem countingIntegral_sub {C : ℝ → ℕ} (hmono : Monotone C) (Φ Ψ : ℝ → ℝ) (a b : ℝ) :
    countingIntegral C (fun s ↦ Φ s - Ψ s) a b =
      countingIntegral C Φ a b - countingIntegral C Ψ a b := by
  simp only [countingIntegral_eq_sum_toFinset hmono, mul_sub, Finset.sum_sub_distrib]

/-- Scalar-multiplication linearity of `countingIntegral`. -/
theorem countingIntegral_const_mul {C : ℝ → ℕ} (hmono : Monotone C) (c : ℝ) (Φ : ℝ → ℝ)
    (a b : ℝ) :
    countingIntegral C (fun s ↦ c * Φ s) a b = c * countingIntegral C Φ a b := by
  rw [countingIntegral_eq_sum_toFinset hmono, countingIntegral_eq_sum_toFinset hmono,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Interval additivity of `countingIntegral` over adjacent half-open intervals `(a, b]` and
`(b, c]`. -/
theorem countingIntegral_add_adjacent {C : ℝ → ℕ} (hmono : Monotone C) {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (Φ : ℝ → ℝ) :
    countingIntegral C Φ a b + countingIntegral C Φ b c = countingIntegral C Φ a c := by
  classical
  simp only [countingIntegral_eq_sum_toFinset hmono]
  have hdisj : Disjoint (finite_jumpSet_Ioc hmono a b).toFinset
      (finite_jumpSet_Ioc hmono b c).toFinset := by
    rw [Finset.disjoint_left]
    intro s hs₁ hs₂
    rw [Set.Finite.mem_toFinset] at hs₁ hs₂
    exact not_lt_of_ge hs₁.1.2 hs₂.1.1
  rw [← Finset.sum_union hdisj]
  congr 1
  ext s
  simp only [Finset.mem_union, Set.Finite.mem_toFinset]
  change (s ∈ Set.Ioc a b ∧ 0 < countingJump C s) ∨ (s ∈ Set.Ioc b c ∧ 0 < countingJump C s) ↔
    s ∈ Set.Ioc a c ∧ 0 < countingJump C s
  rw [← Set.Ioc_union_Ioc_eq_Ioc hab hbc, Set.mem_union]
  tauto

/-- Decomposition of `countingIntegral` at its right endpoint `t > a` into the strictly prior
integral `countingIntegralLeft` plus the endpoint jump. -/
theorem countingIntegral_eq_left_add_jump {C : ℝ → ℕ} (hmono : Monotone C) (Φ : ℝ → ℝ)
    {a t : ℝ} (hat : a < t) :
    countingIntegral C Φ a t =
      countingIntegralLeft C Φ a t + (countingJump C t : ℝ) * Φ t := by
  classical
  rw [countingIntegral_eq_sum_toFinset hmono, countingIntegralLeft_eq_sum_toFinset hmono]
  have ht_notMem : t ∉ (finite_jumpSet_Ioo hmono a t).toFinset := by simp
  by_cases hjt : 0 < countingJump C t
  · have hFR : (finite_jumpSet_Ioc hmono a t).toFinset =
        insert t (finite_jumpSet_Ioo hmono a t).toFinset := by
      ext s
      simp only [Finset.mem_insert, Set.Finite.mem_toFinset]
      change (s ∈ Set.Ioc a t ∧ 0 < countingJump C s) ↔
        s = t ∨ (s ∈ Set.Ioo a t ∧ 0 < countingJump C s)
      simp only [Set.mem_Ioc, Set.mem_Ioo]
      constructor
      · rintro ⟨⟨has, hst⟩, hjs⟩
        rcases hst.eq_or_lt with rfl | hslt
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨has, hslt⟩, hjs⟩
      · rintro (rfl | ⟨⟨has, hslt⟩, hjs⟩)
        · exact ⟨⟨hat, le_rfl⟩, hjt⟩
        · exact ⟨⟨has, hslt.le⟩, hjs⟩
    rw [hFR, Finset.sum_insert ht_notMem, add_comm]
  · have hjt0 : countingJump C t = 0 := Nat.eq_zero_of_not_pos hjt
    have hFR : (finite_jumpSet_Ioc hmono a t).toFinset =
        (finite_jumpSet_Ioo hmono a t).toFinset := by
      ext s
      simp only [Set.Finite.mem_toFinset]
      change (s ∈ Set.Ioc a t ∧ 0 < countingJump C s) ↔
        (s ∈ Set.Ioo a t ∧ 0 < countingJump C s)
      simp only [Set.mem_Ioc, Set.mem_Ioo]
      refine ⟨fun ⟨⟨has, hst⟩, hjs⟩ ↦ ⟨⟨has, hst.lt_of_ne ?_⟩, hjs⟩,
        fun ⟨⟨has, hslt⟩, hjs⟩ ↦ ⟨⟨has, hslt.le⟩, hjs⟩⟩
      rintro rfl
      exact hjt hjs
    rw [hFR, hjt0]
    simp

/-- Decomposition of `compensatedIntegral` at its right endpoint `t > a` into
`compensatedIntegralLeft` plus the endpoint jump. -/
theorem compensatedIntegral_eq_left_add_jump {C : ℝ → ℕ} (hmono : Monotone C) (lam Φ : ℝ → ℝ)
    {a t : ℝ} (hat : a < t) :
    compensatedIntegral C lam Φ a t =
      compensatedIntegralLeft C lam Φ a t + (countingJump C t : ℝ) * Φ t := by
  rw [compensatedIntegral_apply, compensatedIntegralLeft_apply,
    countingIntegral_eq_left_add_jump hmono Φ hat]
  ring

/-- On a jump-free open tail `(u_L, u)`, `countingIntegralLeft` on `(a, u)` coincides with
`countingIntegral` on `(a, u_L]`. -/
theorem countingIntegralLeft_eq_countingIntegral_of_no_jumps {C : ℝ → ℕ}
    (hmono : Monotone C) (Φ : ℝ → ℝ) {a u_L u : ℝ} (hu : u_L < u)
    (hno : ∀ s ∈ Set.Ioo u_L u, countingJump C s = 0) :
    countingIntegralLeft C Φ a u = countingIntegral C Φ a u_L := by
  rw [countingIntegralLeft_eq_sum_toFinset hmono, countingIntegral_eq_sum_toFinset hmono]
  congr 1
  ext s
  simp only [Set.Finite.mem_toFinset]
  change (s ∈ Set.Ioo a u ∧ 0 < countingJump C s) ↔ (s ∈ Set.Ioc a u_L ∧ 0 < countingJump C s)
  simp only [Set.mem_Ioo, Set.mem_Ioc]
  constructor
  · rintro ⟨⟨has, hsu⟩, hjs⟩
    refine ⟨⟨has, le_of_not_gt fun hs_gt ↦ ?_⟩, hjs⟩
    exact hjs.ne' (hno s ⟨hs_gt, hsu⟩)
  · rintro ⟨⟨has, hsL⟩, hjs⟩
    exact ⟨⟨has, hsL.trans_lt hu⟩, hjs⟩

private theorem countingIntegral_one_aux {C : ℝ → ℕ} (hmono : Monotone C)
    (hrc : ∀ s, ∃ δ > 0, ∀ u, s ≤ u → u < s + δ → C u = C s) (a : ℝ) :
    ∀ (n : ℕ) (b : ℝ), a ≤ b → (finite_jumpSet_Ioc hmono a b).toFinset.card = n →
      countingIntegral C (fun _ ↦ 1) a b = (C b : ℝ) - (C a : ℝ)
  | 0, b, hab, hcard => by
      have hempty := Finset.card_eq_zero.mp hcard
      have hno : ∀ s ∈ Set.Ioc a b, countingJump C s = 0 := by
        intro s hs
        by_contra hne
        have hmem : s ∈ (finite_jumpSet_Ioc hmono a b).toFinset := by
          rw [Set.Finite.mem_toFinset]
          exact ⟨hs, Nat.pos_of_ne_zero hne⟩
        rw [hempty] at hmem
        exact Finset.notMem_empty s hmem
      have hCb : C b = C a := eq_of_no_jumps_Ioc hmono hrc hno b ⟨hab, le_rfl⟩
      rw [countingIntegral_eq_sum_toFinset hmono, hempty, Finset.sum_empty, hCb, sub_self]
  | n + 1, b, _, hcard => by
      classical
      let J := (finite_jumpSet_Ioc hmono a b).toFinset
      have hJcard : J.card = n + 1 := hcard
      have hJne : J.Nonempty := Finset.card_pos.mp (by omega)
      let m := J.max' hJne
      have hm_mem : m ∈ J := Finset.max'_mem J hJne
      have hm_sep : m ∈ Set.Ioc a b ∧ 0 < countingJump C m :=
        (Set.Finite.mem_toFinset _).mp hm_mem
      have hno_mb : ∀ s ∈ Set.Ioc m b, countingJump C s = 0 := by
        intro s hs
        by_contra hne
        have hsJ : s ∈ J := (Set.Finite.mem_toFinset _).mpr
          ⟨⟨hm_sep.1.1.trans hs.1, hs.2⟩, Nat.pos_of_ne_zero hne⟩
        exact not_lt_of_ge (Finset.le_max' J s hsJ) hs.1
      have hCb : C b = C m := eq_of_no_jumps_Ioc hmono hrc hno_mb b ⟨hm_sep.1.2, le_rfl⟩
      have hmb_zero : countingIntegral C (fun _ ↦ 1) m b = 0 := by
        rw [countingIntegral_eq_sum_toFinset hmono]
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        rw [Set.Finite.mem_toFinset] at hs
        rw [hno_mb s hs.1]
        simp
      rw [← countingIntegral_add_adjacent hmono hm_sep.1.1.le hm_sep.1.2, hmb_zero, add_zero,
        countingIntegral_eq_left_add_jump hmono _ hm_sep.1.1]
      have hmlc : leftCount C m ≤ C m := leftCount_le hmono m
      let J' := J.erase m
      by_cases hJ' : J'.Nonempty
      · let m' := J'.max' hJ'
        have hm'_mem : m' ∈ J' := Finset.max'_mem J' hJ'
        have hm'_lt : m' < m := lt_of_le_of_ne
          (Finset.le_max' J m' (Finset.mem_of_mem_erase hm'_mem)) (Finset.ne_of_mem_erase hm'_mem)
        have hm'_Ioc : m' ∈ Set.Ioc a b :=
          ((Set.Finite.mem_toFinset _).mp (Finset.mem_of_mem_erase hm'_mem)).1
        have hno_m'm : ∀ s ∈ Set.Ioo m' m, countingJump C s = 0 := by
          intro s hs
          by_contra hne
          have hsJ : s ∈ J := (Set.Finite.mem_toFinset _).mpr
            ⟨⟨hm'_Ioc.1.trans hs.1, hs.2.le.trans hm_sep.1.2⟩, Nat.pos_of_ne_zero hne⟩
          have hsJ' : s ∈ J' := Finset.mem_erase.mpr ⟨hs.2.ne, hsJ⟩
          exact not_lt_of_ge (Finset.le_max' J' s hsJ') hs.1
        have hleft_eq : countingIntegralLeft C (fun _ ↦ 1) a m =
            countingIntegral C (fun _ ↦ 1) a m' :=
          countingIntegralLeft_eq_countingIntegral_of_no_jumps hmono _ hm'_lt hno_m'm
        have hJ'_eq : (finite_jumpSet_Ioc hmono a m').toFinset = J' := by
          ext s
          simp only [J', J, Finset.mem_erase, Set.Finite.mem_toFinset]
          change (s ∈ Set.Ioc a m' ∧ 0 < countingJump C s) ↔
            s ≠ m ∧ (s ∈ Set.Ioc a b ∧ 0 < countingJump C s)
          simp only [Set.mem_Ioc]
          refine ⟨fun ⟨⟨has, hsm'⟩, hjs⟩ ↦ ⟨(hsm'.trans_lt hm'_lt).ne, ⟨has, hsm'.trans hm'_Ioc.2⟩,
            hjs⟩, fun ⟨hsm, ⟨has, hsb⟩, hjs⟩ ↦ ⟨⟨has, ?_⟩, hjs⟩⟩
          exact Finset.le_max' J' s (Finset.mem_erase.mpr ⟨hsm, (Set.Finite.mem_toFinset _).mpr
            ⟨⟨has, hsb⟩, hjs⟩⟩)
        have hcard' : (finite_jumpSet_Ioc hmono a m').toFinset.card = n := by
          rw [hJ'_eq, Finset.card_erase_of_mem hm_mem, hJcard]
          omega
        have hih := countingIntegral_one_aux hmono hrc a n m' hm'_Ioc.1.le hcard'
        have hlc_m : leftCount C m = C m' := leftCount_eq_of_no_jumps_Ioo hmono hrc hm'_lt hno_m'm
        rw [hleft_eq, hih, countingJump_apply, Nat.cast_sub hmlc, hlc_m, hCb, mul_one]
        ring
      · have hno_am : ∀ s ∈ Set.Ioo a m, countingJump C s = 0 := by
          intro s hs
          by_contra hne
          have hsJ : s ∈ J := (Set.Finite.mem_toFinset _).mpr
            ⟨⟨hs.1, hs.2.le.trans hm_sep.1.2⟩, Nat.pos_of_ne_zero hne⟩
          have hsJ' : s ∈ J' := Finset.mem_erase.mpr ⟨hs.2.ne, hsJ⟩
          exact hJ' ⟨s, hsJ'⟩
        have hleft0 : countingIntegralLeft C (fun _ ↦ 1) a m = 0 := by
          rw [countingIntegralLeft_eq_sum_toFinset hmono]
          refine Finset.sum_eq_zero fun s hs ↦ ?_
          rw [Set.Finite.mem_toFinset] at hs
          rw [hno_am s hs.1]
          simp
        have hlc_m : leftCount C m = C a :=
          leftCount_eq_of_no_jumps_Ioo hmono hrc hm_sep.1.1 hno_am
        rw [hleft0, zero_add, countingJump_apply, Nat.cast_sub hmlc, hlc_m, hCb, mul_one]

/-- Pathwise Stieltjes counting integral of `1` over `(a, b]` equals `C(b) - C(a)`. -/
theorem countingIntegral_one {C : ℝ → ℕ} (hmono : Monotone C)
    (hrc : ∀ s, ∃ δ > 0, ∀ u, s ≤ u → u < s + δ → C u = C s) {a b : ℝ} (hab : a ≤ b) :
    countingIntegral C (fun _ ↦ 1) a b = (C b : ℝ) - (C a : ℝ) :=
  countingIntegral_one_aux hmono hrc a _ b hab rfl

/-- Linearity of `compensatedIntegral` under addition of integrands. -/
theorem compensatedIntegral_add {C : ℝ → ℕ} (hmono : Monotone C) {lam Φ Ψ : ℝ → ℝ} {a b : ℝ}
    (hΦ : IntervalIntegrable (fun s ↦ lam s * Φ s) volume a b)
    (hΨ : IntervalIntegrable (fun s ↦ lam s * Ψ s) volume a b) :
    compensatedIntegral C lam (fun s ↦ Φ s + Ψ s) a b =
      compensatedIntegral C lam Φ a b + compensatedIntegral C lam Ψ a b := by
  simp only [compensatedIntegral_apply, countingIntegral_add hmono, mul_add]
  rw [intervalIntegral.integral_add hΦ hΨ]
  ring

/-- Linearity of `compensatedIntegral` under subtraction of integrands. -/
theorem compensatedIntegral_sub {C : ℝ → ℕ} (hmono : Monotone C) {lam Φ Ψ : ℝ → ℝ} {a b : ℝ}
    (hΦ : IntervalIntegrable (fun s ↦ lam s * Φ s) volume a b)
    (hΨ : IntervalIntegrable (fun s ↦ lam s * Ψ s) volume a b) :
    compensatedIntegral C lam (fun s ↦ Φ s - Ψ s) a b =
      compensatedIntegral C lam Φ a b - compensatedIntegral C lam Ψ a b := by
  simp only [compensatedIntegral_apply, countingIntegral_sub hmono, mul_sub]
  rw [intervalIntegral.integral_sub hΦ hΨ]
  ring

/-- Scalar-multiplication linearity of `compensatedIntegral`. -/
theorem compensatedIntegral_const_mul {C : ℝ → ℕ} (hmono : Monotone C) (c : ℝ)
    (lam Φ : ℝ → ℝ) (a b : ℝ) :
    compensatedIntegral C lam (fun s ↦ c * Φ s) a b =
      c * compensatedIntegral C lam Φ a b := by
  simp only [compensatedIntegral_apply, countingIntegral_const_mul hmono]
  have hmul : (fun s ↦ lam s * (c * Φ s)) = fun s ↦ c * (lam s * Φ s) :=
    funext fun _ ↦ by ring
  rw [hmul, intervalIntegral.integral_const_mul]
  ring

/-- Interval additivity of `compensatedIntegral` over adjacent intervals `(a, b]` and `(b, c]`. -/
theorem compensatedIntegral_add_adjacent {C : ℝ → ℕ} (hmono : Monotone C) {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) {lam Φ : ℝ → ℝ}
    (h₁ : IntervalIntegrable (fun s ↦ lam s * Φ s) volume a b)
    (h₂ : IntervalIntegrable (fun s ↦ lam s * Φ s) volume b c) :
    compensatedIntegral C lam Φ a b + compensatedIntegral C lam Φ b c =
      compensatedIntegral C lam Φ a c := by
  simp only [compensatedIntegral_apply, ← countingIntegral_add_adjacent hmono hab hbc]
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂]
  ring

/-- Integrating `1` against the compensated reaction count recovers `R̃_k(t)`
(`eq:compensated_poisson`). -/
theorem compensatedIntegral_one_eq_compensatedReactionCount {N M : ℕ}
    (net : StochasticReactionNetwork N M) (X : ℝ → (Fin N → ℕ)) (R : Fin M → ℝ → ℕ)
    (k : Fin M) {t : ℝ} (hmono : Monotone (R k))
    (hrc : ∀ s, ∃ δ > 0, ∀ u, s ≤ u → u < s + δ → R k u = R k s)
    (h0 : R k 0 = 0) (ht : 0 ≤ t) :
    compensatedIntegral (R k) (fun s ↦ net.propensity k (X s)) (fun _ ↦ 1) 0 t =
      compensatedReactionCount net X R k t := by
  rw [compensatedIntegral_apply, compensatedReactionCount_apply,
    countingIntegral_one hmono hrc ht, h0]
  simp

end CountingPathAPI

/-! ### 2. Trajectory Structure Lemmas on `IsReactionTrajectoryOn` -/

section TrajectoryStructure

/-- Total set of reaction jump times of `(X, R)` in `(a, b]` is finite. -/
theorem IsReactionTrajectoryOn.finite_jumps {N M : ℕ} {net : StochasticReactionNetwork N M}
    {T : ℝ} {q : Fin M → (Fin N → ℕ) → ℝ → ℝ} {x₀ : Fin N → ℕ}
    {X : ℝ → (Fin N → ℕ)} {R : Fin M → ℝ → ℕ}
    (htraj : IsReactionTrajectoryOn net T q x₀ X R) (a b : ℝ) :
    {s ∈ Set.Ioc a b | ∃ k : Fin M, 0 < countingJump (R k) s}.Finite := by
  have heq : {s ∈ Set.Ioc a b | ∃ k : Fin M, 0 < countingJump (R k) s} =
      ⋃ k : Fin M, {s ∈ Set.Ioc a b | 0 < countingJump (R k) s} := by
    ext s
    simp
  rw [heq]
  exact Set.finite_iUnion fun k ↦ finite_jumpSet_Ioc (htraj.count_mono k) a b

/-- At every `s ∈ (0, T]`, `rtcPreJumpState` agrees with `X u` at some prior time `u ∈ [0, s)`,
so its integer cast equals `x₀ + ∑_k ζ_k R_k(s⁻)` without truncation. -/
theorem IsReactionTrajectoryOn.coe_rtcPreJumpState {N M : ℕ}
    {net : StochasticReactionNetwork N M} {T : ℝ} {q : Fin M → (Fin N → ℕ) → ℝ → ℝ}
    {x₀ : Fin N → ℕ} {X : ℝ → (Fin N → ℕ)} {R : Fin M → ℝ → ℕ}
    (htraj : IsReactionTrajectoryOn net T q x₀ X R) {s : ℝ} (hs : s ∈ Set.Ioc 0 T) (i : Fin N) :
    (rtcPreJumpState net x₀ R s i : ℤ) =
      (x₀ i : ℤ) + ∑ k : Fin M, net.stoich k i * (leftCount (R k) s : ℤ) := by
  classical
  choose δ hδpos hδeq using fun k : Fin M ↦ exists_Ioo_eq_leftCount (htraj.count_mono k) s
  let S : Finset ℝ := insert 0 (Finset.univ.image fun k : Fin M ↦ s - δ k)
  have hSne : S.Nonempty := Finset.insert_nonempty _ _
  have hmax_lt : S.max' hSne < s := by
    rw [Finset.max'_lt_iff]
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact hs.1
    · rcases Finset.mem_image.mp hv' with ⟨k, _, rfl⟩
      exact sub_lt_self s (hδpos k)
  let u : ℝ := (S.max' hSne + s) / 2
  have h0_le : 0 ≤ S.max' hSne := Finset.le_max' S 0 (Finset.mem_insert_self 0 _)
  have hu0 : 0 ≤ u := by dsimp only [u]; linarith [hs.1]
  have hus : u < s := by dsimp only [u]; linarith
  have huR : ∀ k : Fin M, R k u = leftCount (R k) s := fun k ↦ by
    apply hδeq k u
    refine ⟨?_, hus⟩
    have hk_le : s - δ k ≤ S.max' hSne := Finset.le_max' S _
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
    dsimp only [u]
    linarith
  have hrtc := htraj.rtc_eq u hu0 (hus.le.trans hs.2) i
  simp_rw [huR] at hrtc
  rw [rtcPreJumpState_apply, ← hrtc, Int.toNat_natCast]

/-- When no reaction channel jumps at `s ∈ (0, T]`, the pre-jump state equals `X(s)`. -/
theorem IsReactionTrajectoryOn.rtcPreJumpState_eq_of_no_jump {N M : ℕ}
    {net : StochasticReactionNetwork N M} {T : ℝ} {q : Fin M → (Fin N → ℕ) → ℝ → ℝ}
    {x₀ : Fin N → ℕ} {X : ℝ → (Fin N → ℕ)} {R : Fin M → ℝ → ℕ}
    (htraj : IsReactionTrajectoryOn net T q x₀ X R) {s : ℝ} (hs : s ∈ Set.Ioc 0 T)
    (hno : ∀ k : Fin M, countingJump (R k) s = 0) :
    rtcPreJumpState net x₀ R s = X s := by
  ext i
  have hlc : ∀ k : Fin M, leftCount (R k) s = R k s := fun k ↦ by
    have hle := leftCount_le (htraj.count_mono k) s
    have hj := hno k
    rw [countingJump_apply] at hj
    omega
  rw [rtcPreJumpState_apply]
  simp_rw [hlc]
  rw [← htraj.rtc_eq s hs.1.le hs.2 i, Int.toNat_natCast]

/-- At a jump time `s ∈ (0, T]` of reaction channel `k₀`, the jump is unit and isolated,
the active propensity is positive, and `X(s) = displaceState (X(s⁻)) ζ_{k₀}`. -/
theorem IsReactionTrajectoryOn.jump_target_eq {N M : ℕ}
    {net : StochasticReactionNetwork N M} {T : ℝ} {q : Fin M → (Fin N → ℕ) → ℝ → ℝ}
    {x₀ : Fin N → ℕ} {X : ℝ → (Fin N → ℕ)} {R : Fin M → ℝ → ℕ}
    (htraj : IsReactionTrajectoryOn net T q x₀ X R) {s : ℝ} (hs : s ∈ Set.Ioc 0 T)
    {k₀ : Fin M} (hk₀ : 0 < countingJump (R k₀) s) :
    countingJump (R k₀) s = 1 ∧
      (∀ k : Fin M, k ≠ k₀ → countingJump (R k) s = 0) ∧
      0 < q k₀ (rtcPreJumpState net x₀ R s) s ∧
      IsNonnegDisplaced (rtcPreJumpState net x₀ R s) (net.stoich k₀) ∧
      X s = displaceState (rtcPreJumpState net x₀ R s) (net.stoich k₀) := by
  classical
  have hsum := htraj.unit_disjoint_jumps s hs.1 hs.2
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀)] at hsum
  have hk₀_eq : countingJump (R k₀) s = 1 := by omega
  have herase_zero : ∑ k ∈ Finset.univ.erase k₀, countingJump (R k) s = 0 := by omega
  have hother : ∀ k : Fin M, k ≠ k₀ → countingJump (R k) s = 0 := fun k hk ↦
    Finset.sum_eq_zero_iff.mp herase_zero k (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
  have hqpos := htraj.jump_propensity_pos k₀ s hs.1 hs.2 hk₀
  have hstep : ∀ i : Fin N,
      (X s i : ℤ) = (rtcPreJumpState net x₀ R s i : ℤ) + net.stoich k₀ i := fun i ↦ by
    rw [htraj.rtc_eq s hs.1.le hs.2 i, htraj.coe_rtcPreJumpState hs i, add_assoc]
    congr 1
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀),
      ← Finset.add_sum_erase Finset.univ (fun k ↦ net.stoich k i * (leftCount (R k) s : ℤ))
        (Finset.mem_univ k₀)]
    have hRk₀ : (R k₀ s : ℤ) = (leftCount (R k₀) s : ℤ) + 1 := by
      have hle := leftCount_le (htraj.count_mono k₀) s
      rw [countingJump_apply] at hk₀_eq
      omega
    have hRest : ∑ k ∈ Finset.univ.erase k₀, net.stoich k i * (R k s : ℤ) =
        ∑ k ∈ Finset.univ.erase k₀, net.stoich k i * (leftCount (R k) s : ℤ) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hle := leftCount_le (htraj.count_mono k) s
      have hj := hother k (Finset.mem_erase.mp hk).1
      rw [countingJump_apply] at hj
      have hkeq : R k s = leftCount (R k) s := by omega
      rw [hkeq]
    rw [hRk₀, hRest]
    ring
  refine ⟨hk₀_eq, hother, hqpos, isNonnegDisplaced_iff.mpr fun i ↦ ?_, ?_⟩
  · linarith [hstep i, Int.natCast_nonneg (X s i)]
  · ext i
    rw [displaceState_apply, ← hstep i, Int.toNat_natCast]

/-- On `(a, b] ⊆ (0, T]`, `rtcPreJumpState` agrees with `X` outside finitely many jump times,
hence almost everywhere with respect to Lebesgue measure. -/
theorem IsReactionTrajectoryOn.rtcPreJumpState_ae_eq {N M : ℕ}
    {net : StochasticReactionNetwork N M} {T : ℝ} {q : Fin M → (Fin N → ℕ) → ℝ → ℝ}
    {x₀ : Fin N → ℕ} {X : ℝ → (Fin N → ℕ)} {R : Fin M → ℝ → ℕ}
    (htraj : IsReactionTrajectoryOn net T q x₀ X R) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ T) :
    rtcPreJumpState net x₀ R =ᵐ[volume.restrict (Set.Ioc a b)] X := by
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
  have hae : {s ∈ Set.Ioc a b | ∃ k : Fin M, 0 < countingJump (R k) s}ᶜ ∈ ae volume := by
    rw [mem_ae_iff, compl_compl]
    exact (htraj.finite_jumps a b).countable.measure_zero volume
  refine Filter.mem_of_superset hae fun s hs hsI ↦ ?_
  have hno : ∀ k : Fin M, countingJump (R k) s = 0 := fun k ↦ by
    by_contra hne
    exact hs ⟨hsI, k, Nat.pos_of_ne_zero hne⟩
  exact htraj.rtcPreJumpState_eq_of_no_jump ⟨lt_of_le_of_lt ha hsI.1, hsI.2.trans hb⟩ hno

/-- Interval integral of `F(X(s⁻), s)` equals that of `F(X(s), s)` along any RTC trajectory. -/
theorem IsReactionTrajectoryOn.intervalIntegral_rtcPreJumpState_eq {N M : ℕ}
    {net : StochasticReactionNetwork N M} {T : ℝ} {q : Fin M → (Fin N → ℕ) → ℝ → ℝ}
    {x₀ : Fin N → ℕ} {X : ℝ → (Fin N → ℕ)} {R : Fin M → ℝ → ℕ}
    (htraj : IsReactionTrajectoryOn net T q x₀ X R) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) (F : (Fin N → ℕ) → ℝ → ℝ) :
    (∫ s in a..b, F (rtcPreJumpState net x₀ R s) s) = ∫ s in a..b, F (X s) s := by
  apply intervalIntegral.integral_congr_ae
  have hae := (ae_restrict_iff' measurableSet_Ioc).mp (htraj.rtcPreJumpState_ae_eq ha hb)
  filter_upwards [hae] with s hs hsI
  rw [Set.uIoc_of_le hab] at hsI
  rw [hs hsI]

/-- Finite strictly increasing partition of `[a, b] ⊆ [0, T]` into jump-free subintervals
`[pts j.castSucc, pts j.succ)` on which `X` and all `R k` are constant and `rtcPreJumpState` at
`pts j.succ` equals `X (pts j.castSucc)`. -/
theorem IsReactionTrajectoryOn.piecewise_constant_partition {N M : ℕ}
    {net : StochasticReactionNetwork N M} {T : ℝ} {q : Fin M → (Fin N → ℕ) → ℝ → ℝ}
    {x₀ : Fin N → ℕ} {X : ℝ → (Fin N → ℕ)} {R : Fin M → ℝ → ℕ}
    (htraj : IsReactionTrajectoryOn net T q x₀ X R) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    ∃ (m : ℕ) (pts : Fin (m + 1) → ℝ),
      pts 0 = a ∧ pts (Fin.last m) = b ∧ StrictMono pts ∧
      (∀ j : Fin m, ∀ u ∈ Set.Ico (pts j.castSucc) (pts j.succ),
        X u = X (pts j.castSucc) ∧ ∀ k : Fin M, R k u = R k (pts j.castSucc)) ∧
      (∀ j : Fin m, rtcPreJumpState net x₀ R (pts j.succ) = X (pts j.castSucc)) ∧
      {s ∈ Set.Ioc a b | ∃ k : Fin M, 0 < countingJump (R k) s} ⊆
        Set.range (fun j : Fin m ↦ pts j.succ) := by
  classical
  let J := (htraj.finite_jumps a b).toFinset
  let S : Finset ℝ := insert a (insert b J)
  have ha_mem : a ∈ S := Finset.mem_insert_self a _
  have hb_mem : b ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self b _)
  have hSne : S.Nonempty := ⟨a, ha_mem⟩
  have hS_bounds : ∀ x ∈ S, a ≤ x ∧ x ≤ b := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨le_rfl, hab⟩
    · rcases Finset.mem_insert.mp hx with rfl | hxJ
      · exact ⟨hab, le_rfl⟩
      · have hIoc := ((Set.Finite.mem_toFinset _).mp hxJ).1
        exact ⟨hIoc.1.le, hIoc.2⟩
  let m : ℕ := S.card - 1
  have hcard : S.card = m + 1 := by
    have hpos : 0 < S.card := Finset.card_pos.mpr hSne
    omega
  let emb := S.orderEmbOfFin hcard
  let pts : Fin (m + 1) → ℝ := fun i ↦ emb i
  have hpts_mono : StrictMono pts := emb.strictMono
  have hpts0 : pts 0 = a := by
    change S.orderEmbOfFin hcard ⟨0, Nat.zero_lt_succ m⟩ = a
    rw [Finset.orderEmbOfFin_zero hcard (Nat.zero_lt_succ m)]
    exact le_antisymm (Finset.min'_le S a ha_mem)
      ((Finset.le_min'_iff S hSne).mpr fun x hx ↦ (hS_bounds x hx).1)
  have hpts_last : pts (Fin.last m) = b := by
    have hl := Finset.orderEmbOfFin_last hcard (Nat.zero_lt_succ m)
    have hl' : S.orderEmbOfFin hcard (Fin.last m) = S.max' hSne := by
      simpa [Fin.last] using hl
    change S.orderEmbOfFin hcard (Fin.last m) = b
    rw [hl']
    exact le_antisymm ((Finset.max'_le_iff S hSne).mpr fun x hx ↦ (hS_bounds x hx).2)
      (Finset.le_max' S b hb_mem)
  have hno_open : ∀ (j : Fin m) (k : Fin M),
      ∀ s ∈ Set.Ioo (pts j.castSucc) (pts j.succ), countingJump (R k) s = 0 := by
    intro j k s hs
    have haL : a ≤ pts j.castSucc := hpts0 ▸ hpts_mono.monotone (Fin.zero_le _)
    have hRb : pts j.succ ≤ b := hpts_last ▸ hpts_mono.monotone (Fin.le_last _)
    by_contra hne
    have hsJ : s ∈ J := (Set.Finite.mem_toFinset _).mpr
      ⟨⟨lt_of_le_of_lt haL hs.1, hs.2.le.trans hRb⟩, k, Nat.pos_of_ne_zero hne⟩
    have hsS : s ∈ (S : Set ℝ) :=
      Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hsJ))
    rw [← Finset.range_orderEmbOfFin S hcard] at hsS
    obtain ⟨i, rfl⟩ := hsS
    have h1 : (j : ℕ) < (i : ℕ) := Fin.lt_def.mp (hpts_mono.lt_iff_lt.mp hs.1)
    have h2 : (i : ℕ) < (j : ℕ) + 1 := Fin.lt_def.mp (hpts_mono.lt_iff_lt.mp hs.2)
    omega
  refine ⟨m, pts, hpts0, hpts_last, hpts_mono, ?_, ?_, ?_⟩
  · intro j u hu
    have haL : a ≤ pts j.castSucc := hpts0 ▸ hpts_mono.monotone (Fin.zero_le _)
    have hRb : pts j.succ ≤ b := hpts_last ▸ hpts_mono.monotone (Fin.le_last _)
    have hR_eq : ∀ k : Fin M, R k u = R k (pts j.castSucc) := fun k ↦
      eq_of_no_jumps_Ico (htraj.count_mono k) (htraj.count_right_continuous k)
        (hno_open j k) u hu
    refine ⟨?_, hR_eq⟩
    ext i
    have h1 := htraj.rtc_eq u (ha.trans (haL.trans hu.1)) ((hu.2.le.trans hRb).trans hb) i
    have h2 := htraj.rtc_eq (pts j.castSucc) (ha.trans haL)
      ((hpts_mono j.castSucc_lt_succ).le.trans (hRb.trans hb)) i
    simp_rw [hR_eq] at h1
    exact Int.ofNat.inj (h1.trans h2.symm)
  · intro j
    have haL : a ≤ pts j.castSucc := hpts0 ▸ hpts_mono.monotone (Fin.zero_le _)
    have hRb : pts j.succ ≤ b := hpts_last ▸ hpts_mono.monotone (Fin.le_last _)
    have hlt : pts j.castSucc < pts j.succ := hpts_mono j.castSucc_lt_succ
    have hlc : ∀ k : Fin M, leftCount (R k) (pts j.succ) = R k (pts j.castSucc) := fun k ↦
      leftCount_eq_of_no_jumps_Ioo (htraj.count_mono k) (htraj.count_right_continuous k)
        hlt (hno_open j k)
    ext i
    rw [rtcPreJumpState_apply]
    simp_rw [hlc]
    rw [← htraj.rtc_eq (pts j.castSucc) (ha.trans haL) ((hlt.le.trans hRb).trans hb) i,
      Int.toNat_natCast]
  · intro s hs
    have hsJ : s ∈ J := (Set.Finite.mem_toFinset _).mpr hs
    have hsS : s ∈ (S : Set ℝ) :=
      Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hsJ))
    rw [← Finset.range_orderEmbOfFin S hcard] at hsS
    obtain ⟨i, rfl⟩ := hsS
    have hi0 : i ≠ 0 := by
      rintro rfl
      exact hs.1.1.ne' hpts0
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi0
    exact ⟨j, rfl⟩

private lemma ae_ne_point (v : ℝ) : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ v := by
  have hset : {s : ℝ | ¬ s ≠ v} = {v} := by ext s; simp
  rw [ae_iff, hset]
  exact measure_singleton v

/-- Congruence of interval integrals from equality on the open interval `(u, v)`. -/
theorem intervalIntegral_congr_Ioo {f g : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v)
    (hfg : ∀ s ∈ Set.Ioo u v, f s = g s) :
    (∫ s in u..v, f s) = ∫ s in u..v, g s := by
  apply intervalIntegral.integral_congr_ae
  filter_upwards [ae_ne_point v] with s hsv hsI
  rw [Set.uIoc_of_le huv] at hsI
  exact hfg s ⟨hsI.1, hsI.2.lt_of_ne hsv⟩

/-- Transfer of `IntervalIntegrable` from equality on the open interval `(u, v)`. -/
theorem intervalIntegrable_congr_Ioo {f g : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v)
    (hfg : ∀ s ∈ Set.Ioo u v, f s = g s) (hf : IntervalIntegrable f volume u v) :
    IntervalIntegrable g volume u v := by
  refine hf.congr_ae ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [ae_ne_point v] with s hsv hsI
  rw [Set.uIoc_of_le huv] at hsI
  exact hfg s ⟨hsI.1, hsI.2.lt_of_ne hsv⟩

private theorem intervalIntegrable_pts {F : ℝ → ℝ} :
    ∀ {m : ℕ} (pts : Fin (m + 1) → ℝ),
      (∀ j : Fin m, IntervalIntegrable F volume (pts j.castSucc) (pts j.succ)) →
      IntervalIntegrable F volume (pts 0) (pts (Fin.last m))
  | 0, _, _ => IntervalIntegrable.refl
  | m + 1, pts, hsub =>
      (intervalIntegrable_pts (fun i ↦ pts i.castSucc) fun j ↦ hsub j.castSucc).trans
        (hsub (Fin.last m))

/-- Any state-indexed family of interval-integrable functions remains interval-integrable along a
piecewise-constant RTC trajectory `X`. -/
theorem IsReactionTrajectoryOn.intervalIntegrable_comp_state {N M : ℕ}
    {net : StochasticReactionNetwork N M} {T : ℝ} {q : Fin M → (Fin N → ℕ) → ℝ → ℝ}
    {x₀ : Fin N → ℕ} {X : ℝ → (Fin N → ℕ)} {R : Fin M → ℝ → ℕ}
    (htraj : IsReactionTrajectoryOn net T q x₀ X R) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) {φ : (Fin N → ℕ) → ℝ → ℝ}
    (hφ : ∀ y, IntervalIntegrable (φ y) volume a b) :
    IntervalIntegrable (fun s ↦ φ (X s) s) volume a b := by
  obtain ⟨m, pts, hpts0, hpts_last, hpts_mono, hconst, _, _⟩ :=
    htraj.piecewise_constant_partition ha hab hb
  have hsub : ∀ j : Fin m,
      IntervalIntegrable (fun s ↦ φ (X s) s) volume (pts j.castSucc) (pts j.succ) := by
    intro j
    have haL : a ≤ pts j.castSucc := hpts0 ▸ hpts_mono.monotone (Fin.zero_le _)
    have hRb : pts j.succ ≤ b := hpts_last ▸ hpts_mono.monotone (Fin.le_last _)
    have hle : pts j.castSucc ≤ pts j.succ := (hpts_mono j.castSucc_lt_succ).le
    have hy : IntervalIntegrable (φ (X (pts j.castSucc))) volume (pts j.castSucc) (pts j.succ) :=
      (hφ (X (pts j.castSucc))).mono_set
        (by rw [Set.uIcc_of_le hle, Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc haL hRb)
    exact intervalIntegrable_congr_Ioo hle
      (fun s hs ↦ by rw [(hconst j s ⟨hs.1.le, hs.2⟩).1]) hy
  rw [← hpts0, ← hpts_last]
  exact intervalIntegrable_pts pts hsub

end TrajectoryStructure

end Papers.arxiv_2512_06294
