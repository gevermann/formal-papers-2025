module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Balcerzak, Ľubica Holá, Olena
   Karlova, Piotr Szuca, "Borel 1 type mappings and the respective equi-families",
   arXiv:2512.15912, https://arxiv.org/abs/2512.15912. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Descriptive.MartinQSet
public import PaperLib.Topology.Baire.SorgenfreyBaire
public import PaperLib.Topology.TopologicalGroup.PolishIsometryGroup.Basic
public import Papers.arxiv_2512_15912.SingleMap
public import Papers.arxiv_2512_15912.SingleMapDefs

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.Baire.Lemmas

/-!
# Counterexamples and Baire Characterizations for Borel 1 Type Mappings

This module formalizes Sections 2.2 and 2.3 of Balcerzak, Holá, Karlova, and Szuca,
*"Borel 1 type mappings and the respective equi-families"* (`arXiv:2512.15912v3`), proved under
standard Lean axioms:

1. **Counterexamples (Section 2.2)**:
   - `example_2_5` (Example 2.7): `(WS) ∧ (Borel 1) ∧ ¬ (Frag)` on `ℚ` into `ℝ` via the indicator
     of dyadic rationals.
   - `example_2_6` (Example 2.8): `(Cliq) ∧ ¬ (Borel 1) ∧ ¬ (Frag)` on the hereditarily Baire
     metric space `ℝ` into `ℝ` via the indicator of a countable dense subset of `cantorSet`.
   - `example_2_7` (Example 2.9): `(WS) ∧ ¬ (Borel 1) ∧ ¬ (GLP) ∧ ¬ (PCP)` on the hereditarily
     Baire Sorgenfrey line (`TopologicalSpace.SorgenfreyLine.instIsHereditarilyBaireSpace`) into
     separable `ℝ` via the indicator of `TopologicalSpace.SorgenfreyLine.ratCastRange`.
   - `example_2_8` (Example 2.10) and `remark_2_9_nonseparable_id` (Note after Example 2.10):
     under Martin's Axiom and `¬ CH`, `(Borel 1) ∧ ¬ (LP)` for `Metric.DiscreteZeroOne.ofVal` on a
     separable uncountable Q-set `X ⊆ ℝ`
     (`Descriptive.exists_uncountable_qSet_real_of_martinsAxiomFull_not_ch`), and unconditionally
     for `id : X → X` on any nonseparable pseudometric space `X`.
2. **Baire and hereditarily Baire characterizations (Section 2.3)**:
   - `lemma_2_9` (Lemma 2.11): every non-Baire space `X` admits a nonempty open set `U` and a
     fragmentable map `f : X → ℝ` with range in `{1 / (n + 1) : n ∈ ℕ}` that is nowhere
     continuous on `U`, and satisfies `(LP)` whenever every open subset of `X` is $F_\sigma$ (in
     particular, when `X` is perfectly normal).
   - `proposition_2_10` (Proposition 2.12): `BaireSpace X` is equivalent to
     `∀ f : X → ℝ, IsCliquish f → HasPWD f`, and (when open sets are $F_\sigma$, e.g. for
     perfectly normal `X`) to `∀ f : X → ℝ, HasLP f → HasPWD f`.
   - `proposition_2_11` (Proposition 2.13), `corollary_2_12` (Corollary 2.14), and `remark_2_13`
     (Remark 2.15): `TopologicalSpace.IsHereditarilyBaireSpace X` is equivalent to
     `∀ f : X → ℝ, IsFragmentable f → HasPCP f`, to `∀ f : X → ℝ, HasLP f → HasPCP f` when open
     sets are $F_\sigma$, and on pseudometric spaces to `∀ f : X → ℝ, Descriptive.IsBaireOne f →
     HasPCP f`.

## Source correspondence

- `Equi_properties.tex` (`arXiv:2512.15912v3`, Sections 2.2–2.3):
  - Example 2.7: `dyadicRatSet`, `example_2_5`.
  - Example 2.8: `cantorFinSuppSet`, `example_2_6`.
  - Example 2.9: `isWeaklySeparated_of_sorgenfreyLine`, `example_2_7`.
  - Example 2.10 and Note: `example_2_8`, `remark_2_9_nonseparable_id`.
  - Lemma 2.11: `lemma_2_9`, `lemma_2_9_perfectlyNormal`.
  - Proposition 2.12: `proposition_2_10`, `proposition_2_10_perfectlyNormal`.
  - Proposition 2.13: `proposition_2_11`, `proposition_2_11_perfectlyNormal`.
  - Corollary 2.14: `corollary_2_12`.
  - Remark 2.15: `remark_2_13`.
-/

public section

open Filter Function Metric Set TopologicalSpace Topology PaperLib
open scoped ENNReal

namespace Papers.arxiv_2512_15912

/-! ### General helpers on countable `T₁` spaces -/

section CountableT1

/-- Every map out of a countable `T₁` space is Baire class 1 (`Descriptive.IsBaireOne`). -/
theorem isBaireOne_of_countable {X Y : Type*} [TopologicalSpace X] [T1Space X] [Countable X]
    [TopologicalSpace Y] (f : X → Y) : Descriptive.IsBaireOne f := by
  intro V _
  have hcnt : (f ⁻¹' V).Countable := Set.to_countable _
  rcases (f ⁻¹' V).eq_empty_or_nonempty with hemp | hne
  · rw [hemp]
    exact Descriptive.IsBoldfaceSigma0.empty
  · obtain ⟨g, hg⟩ := hcnt.exists_eq_range hne
    rw [Descriptive.isBoldfaceSigma0_two_iff_exists_isClosed]
    refine ⟨fun n ↦ ({g n} : Set X), fun _ ↦ isClosed_singleton, ?_⟩
    rw [hg]
    ext x
    simp

/-- Every map from a countable `T₁` space into a pseudometric space is weakly separated. -/
theorem isWeaklySeparated_of_countable {X Y : Type*} [TopologicalSpace X] [T1Space X]
    [Countable X] [PseudoMetricSpace Y] (f : X → Y) : IsWeaklySeparated f := by
  classical
  intro ε hε
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨fun _ ↦ ∅, fun x ↦ hX.elim x, fun x ↦ hX.elim x⟩
  obtain ⟨e, he⟩ := exists_surjective_nat X
  let B : ℕ → Set X := fun n ↦
    ⋃ k ∈ (Finset.range n).filter (fun k ↦ ε ≤ dist (f (e n)) (f (e k))), ({e k} : Set X)
  have hBc (n : ℕ) : IsClosed (B n) :=
    isClosed_biUnion_finset fun _ _ ↦ isClosed_singleton
  have hen_not_B (n : ℕ) : e n ∉ B n := by
    intro hx
    obtain ⟨k, hk, hxeq⟩ := mem_iUnion₂.mp hx
    rw [mem_singleton_iff] at hxeq
    have hge : ε ≤ dist (f (e n)) (f (e k)) := (Finset.mem_filter.mp hk).2
    rw [← hxeq, dist_self] at hge
    linarith
  let idx (x : X) : ℕ := Nat.find (he x)
  have hidx_spec (x : X) : e (idx x) = x := Nat.find_spec (he x)
  refine ⟨fun x ↦ (B (idx x))ᶜ, fun x ↦ ⟨(hBc (idx x)).isOpen_compl, ?_⟩, fun x y hxy hyx ↦ ?_⟩
  · simpa only [mem_compl_iff, hidx_spec x] using hen_not_B (idx x)
  · rcases lt_trichotomy (idx x) (idx y) with hlt | heq | hgt
    · rw [dist_comm]
      by_contra! hge
      apply hxy
      refine mem_iUnion₂.mpr ⟨idx x, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, ?_⟩, ?_⟩
      · simpa only [hidx_spec x, hidx_spec y] using hge
      · rw [mem_singleton_iff, hidx_spec x]
    · have hxy_eq : x = y := by rw [← hidx_spec x, heq, hidx_spec y]
      rw [hxy_eq, dist_self]
      exact hε
    · by_contra! hge
      apply hyx
      refine mem_iUnion₂.mpr ⟨idx y, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hgt, ?_⟩, ?_⟩
      · simpa only [hidx_spec x, hidx_spec y] using hge
      · rw [mem_singleton_iff, hidx_spec y]

end CountableT1

/-! ### Section 2.2: Counterexamples -/

section Examples

/-- The set of dyadic rationals `k / 2 ^ n` in `ℚ`. -/
@[expose]
def dyadicRatSet : Set ℚ :=
  {q : ℚ | ∃ (k : ℤ) (n : ℕ), q = (k : ℚ) / (2 : ℚ) ^ n}

lemma dyadicRatSet_def :
    dyadicRatSet = {q : ℚ | ∃ (k : ℤ) (n : ℕ), q = (k : ℚ) / (2 : ℚ) ^ n} := rfl

@[simp, grind =]
lemma mem_dyadicRatSet_iff {q : ℚ} :
    q ∈ dyadicRatSet ↔ ∃ (k : ℤ) (n : ℕ), q = (k : ℚ) / (2 : ℚ) ^ n := Iff.rfl

private lemma dense_dyadicRatSet : Dense dyadicRatSet := by
  rw [dense_iff_inter_open]
  intro U hUo ⟨q₀, hq₀U⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo q₀ hq₀U
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  let m : ℕ := n + 1
  have hm_pow : (n : ℝ) + 1 ≤ (2 : ℝ) ^ m := by
    exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hstep_lt : (1 : ℝ) / (2 : ℝ) ^ m < ε :=
    (one_div_le_one_div_of_le (by positivity) hm_pow).trans_lt hn
  let k : ℤ := ⌊(q₀ : ℝ) * (2 : ℝ) ^ m⌋
  let q : ℚ := (k : ℚ) / (2 : ℚ) ^ m
  have hlo : (k : ℝ) ≤ (q₀ : ℝ) * (2 : ℝ) ^ m := Int.floor_le _
  have hhi : (q₀ : ℝ) * (2 : ℝ) ^ m < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hq_real : (q : ℝ) = (k : ℝ) / (2 : ℝ) ^ m := by push_cast [q]; rfl
  have hdist : dist q q₀ < ε := by
    rw [Rat.dist_eq, abs_lt, hq_real]
    constructor
    · rw [lt_sub_iff_add_lt]
      have h1 : (q₀ : ℝ) * (2 : ℝ) ^ m - 1 < (k : ℝ) := by linarith
      have h2 : ((q₀ : ℝ) * (2 : ℝ) ^ m - 1) / (2 : ℝ) ^ m < (k : ℝ) / (2 : ℝ) ^ m :=
        div_lt_div_of_pos_right h1 h2m_pos
      rw [sub_div, mul_div_cancel_right₀ _ h2m_pos.ne'] at h2
      linarith
    · rw [sub_lt_iff_lt_add]
      have h2 : (k : ℝ) / (2 : ℝ) ^ m ≤ (q₀ : ℝ) := by
        rw [div_le_iff₀ h2m_pos]
        exact hlo
      linarith
  exact ⟨q, hball (Metric.mem_ball.mpr hdist), ⟨k, m, rfl⟩⟩

private lemma dense_compl_dyadicRatSet : Dense dyadicRatSetᶜ := by
  rw [dense_iff_inter_open]
  intro U hUo hUne
  obtain ⟨d, hdU, k, n, rfl⟩ := dense_dyadicRatSet.inter_open_nonempty U hUo hUne
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hUo _ hdU
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  have hm_pow : (m : ℝ) + 1 ≤ 3 * (2 : ℝ) ^ m := by
    have h2 : (m : ℝ) + 1 ≤ (2 : ℝ) ^ (m + 1) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := m + 1)).le
    have h2' : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by ring
    have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ m := by positivity
    linarith
  have hstep_lt : (1 : ℝ) / (3 * (2 : ℝ) ^ m) < δ :=
    (one_div_le_one_div_of_le (by positivity) hm_pow).trans_lt hm
  let q : ℚ := (k : ℚ) / (2 : ℚ) ^ n + 1 / (3 * (2 : ℚ) ^ m)
  refine ⟨q, hball (Metric.mem_ball.mpr ?_), ?_⟩
  · rw [Rat.dist_eq]
    have hsub : (q : ℝ) - ((k : ℚ) / (2 : ℚ) ^ n : ℚ) = 1 / (3 * (2 : ℝ) ^ m) := by
      push_cast [q]
      ring
    rw [hsub, abs_of_pos (by positivity)]
    exact hstep_lt
  · rintro ⟨k', n', hq_eq⟩
    have hmul : (q * (3 * (2 : ℚ) ^ (n + m + n')) : ℚ) =
        ((k' : ℚ) / (2 : ℚ) ^ n') * (3 * (2 : ℚ) ^ (n + m + n')) :=
      congrArg (· * (3 * (2 : ℚ) ^ (n + m + n'))) hq_eq
    have hlhs : q * (3 * (2 : ℚ) ^ (n + m + n')) =
        (3 * k * (2 : ℤ) ^ (m + n') + (2 : ℤ) ^ (n + n') : ℤ) := by
      dsimp only [q]
      have hp1 : (2 : ℚ) ^ (n + m + n') = (2 : ℚ) ^ n * (2 : ℚ) ^ (m + n') := by
        rw [← pow_add]; congr 1; omega
      have hp2 : (2 : ℚ) ^ (n + m + n') = (2 : ℚ) ^ m * (2 : ℚ) ^ (n + n') := by
        rw [← pow_add]; congr 1; omega
      push_cast
      calc ((k : ℚ) / (2 : ℚ) ^ n + 1 / (3 * (2 : ℚ) ^ m)) * (3 * (2 : ℚ) ^ (n + m + n'))
          = ((k : ℚ) / (2 : ℚ) ^ n) * (3 * (2 : ℚ) ^ (n + m + n')) +
              (1 / (3 * (2 : ℚ) ^ m)) * (3 * (2 : ℚ) ^ (n + m + n')) := add_mul _ _ _
        _ = ((k : ℚ) / (2 : ℚ) ^ n) * (3 * ((2 : ℚ) ^ n * (2 : ℚ) ^ (m + n'))) +
              (1 / (3 * (2 : ℚ) ^ m)) * (3 * ((2 : ℚ) ^ m * (2 : ℚ) ^ (n + n'))) := by
            congr 1
            · rw [hp1]
            · rw [hp2]
        _ = 3 * (k : ℚ) * (2 : ℚ) ^ (m + n') + (2 : ℚ) ^ (n + n') := by
            field_simp
    have hrhs : ((k' : ℚ) / (2 : ℚ) ^ n') * (3 * (2 : ℚ) ^ (n + m + n')) =
        (3 * k' * (2 : ℤ) ^ (n + m) : ℤ) := by
      have hp3 : (2 : ℚ) ^ (n + m + n') = (2 : ℚ) ^ n' * (2 : ℚ) ^ (n + m) := by
        rw [← pow_add]; congr 1; omega
      push_cast
      rw [hp3]
      field_simp
    rw [hlhs, hrhs] at hmul
    have hint : 3 * k * (2 : ℤ) ^ (m + n') + (2 : ℤ) ^ (n + n') = 3 * k' * (2 : ℤ) ^ (n + m) := by
      exact_mod_cast hmul
    have hdvd3 : (3 : ℤ) ∣ (2 : ℤ) ^ (n + n') :=
      ⟨k' * (2 : ℤ) ^ (n + m) - k * (2 : ℤ) ^ (m + n'), by linarith⟩
    have hdvd3_nat : 3 ∣ 2 ^ (n + n') := by exact_mod_cast hdvd3
    exact absurd (Nat.prime_three.dvd_of_dvd_pow hdvd3_nat) (by decide)

/-- **Example 2.5**: `(WS) ∧ (Borel 1) ∧ ¬ (Frag)` on the metric space `ℚ` into `ℝ`. -/
theorem example_2_5 :
    ∃ f : ℚ → ℝ, IsWeaklySeparated f ∧ Descriptive.IsBaireOne f ∧ ¬ IsFragmentable f := by
  let f : ℚ → ℝ := Set.indicator dyadicRatSet 1
  refine ⟨f, isWeaklySeparated_of_countable f, isBaireOne_of_countable f, fun hfrag ↦ ?_⟩
  obtain ⟨U, hUo, hUne, hdiam⟩ := hfrag (1 / 2) (by positivity) Set.univ isClosed_univ univ_nonempty
  rw [inter_univ] at hUne hdiam
  obtain ⟨x, hxU, hxA⟩ := dense_dyadicRatSet.inter_open_nonempty U hUo hUne
  obtain ⟨y, hyU, hyAc⟩ := dense_compl_dyadicRatSet.inter_open_nonempty U hUo hUne
  have hfx : f x = 1 := Set.indicator_of_mem hxA 1
  have hfy : f y = 0 := Set.indicator_of_notMem hyAc 1
  have hed : edist (f x) (f y) < ENNReal.ofReal (1 / 2) :=
    (Metric.edist_le_ediam_of_mem (mem_image_of_mem f hxU) (mem_image_of_mem f hyU)).trans_lt hdiam
  rw [edist_dist, hfx, hfy, Real.dist_eq, sub_zero, abs_one] at hed
  have hlt : (1 : ℝ) < 1 / 2 := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hed
  linarith

/-- Finitely supported binary sequences `{s : ℕ → Bool | ∃ N : ℕ, ∀ n ≥ N, s n = false}`. -/
@[expose]
def cantorFinSuppSet : Set (ℕ → Bool) :=
  {s : ℕ → Bool | ∃ N : ℕ, ∀ n ≥ N, s n = false}

lemma cantorFinSuppSet_def :
    cantorFinSuppSet = {s : ℕ → Bool | ∃ N : ℕ, ∀ n ≥ N, s n = false} := rfl

@[simp, grind =]
lemma mem_cantorFinSuppSet_iff {s : ℕ → Bool} :
    s ∈ cantorFinSuppSet ↔ ∃ N : ℕ, ∀ n ≥ N, s n = false := Iff.rfl

private lemma countable_cantorFinSuppSet : cantorFinSuppSet.Countable := by
  have heq : cantorFinSuppSet = ⋃ N : ℕ, {s : ℕ → Bool | ∀ n ≥ N, s n = false} := by
    ext s; simp [cantorFinSuppSet]
  rw [heq]
  refine Set.countable_iUnion fun N ↦ ?_
  let proj : {s : ℕ → Bool | ∀ n ≥ N, s n = false} → (Fin N → Bool) :=
    fun s i ↦ s.1 i.1
  have hinj : Function.Injective proj := by
    rintro ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ h
    ext n
    dsimp only
    by_cases hn : n < N
    · exact congrFun h ⟨n, hn⟩
    · rw [hs₁ n (not_lt.mp hn), hs₂ n (not_lt.mp hn)]
  exact Set.countable_coe_iff.mp hinj.countable

private lemma dense_cantorFinSuppSet : Dense cantorFinSuppSet := by
  rw [dense_iff_inter_open]
  intro W hWo ⟨t, htW⟩
  obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp hWo t htW
  let N : ℕ := I.sup id + 1
  let s : ℕ → Bool := fun n ↦ if n < N then t n else false
  refine ⟨s, hsub fun i hi ↦ ?_, ⟨N, fun n hn ↦ ite_eq_right_iff.mpr fun hlt ↦
    False.elim (not_lt.mpr hn hlt)⟩⟩
  have hiN : i < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  have hsi : s i = t i := ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hiN)
  rw [hsi]
  exact (hu i hi).2

private lemma dense_compl_cantorFinSuppSet : Dense cantorFinSuppSetᶜ := by
  rw [dense_iff_inter_open]
  intro W hWo ⟨t, htW⟩
  obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp hWo t htW
  let N : ℕ := I.sup id + 1
  let s : ℕ → Bool := fun n ↦ if n < N then t n else true
  refine ⟨s, hsub fun i hi ↦ ?_, ?_⟩
  · have hiN : i < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
    have hsi : s i = t i := ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hiN)
    rw [hsi]
    exact (hu i hi).2
  · rintro ⟨M, hM⟩
    have hge : max M N ≥ N := le_max_right M N
    have h1 : s (max M N) = true := ite_eq_right_iff.mpr fun hlt ↦ False.elim (not_lt.mpr hge hlt)
    have h2 : s (max M N) = false := hM (max M N) (le_max_left M N)
    rw [h1] at h2
    exact Bool.noConfusion h2

private lemma interior_cantorSet_eq_empty : interior cantorSet = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have _ : PreconnectedSpace (Metric.ball x r) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_ball x r).isPreconnected
  let j : Metric.ball x r → (ℕ → Bool) :=
    fun z ↦ cantorSetHomeomorphNatToBool ⟨z.1, interior_subset (hball z.2)⟩
  have hj_cont : Continuous j :=
    cantorSetHomeomorphNatToBool.continuous.comp (continuous_subtype_val.subtype_mk _)
  have hsubsingleton : (Set.range j).Subsingleton :=
    (isPreconnected_range hj_cont).subsingleton
  have hx_mem : x ∈ Metric.ball x r := Metric.mem_ball_self hr
  have hy_mem : x + r / 2 ∈ Metric.ball x r := by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr)]
    linarith
  have hj_eq : j ⟨x, hx_mem⟩ = j ⟨x + r / 2, hy_mem⟩ :=
    hsubsingleton (mem_range_self ⟨x, hx_mem⟩) (mem_range_self ⟨x + r / 2, hy_mem⟩)
  have h1 : (cantorSetHomeomorphNatToBool.symm (j ⟨x, hx_mem⟩)).1 = x :=
    congrArg Subtype.val
      (cantorSetHomeomorphNatToBool.symm_apply_apply ⟨x, interior_subset (hball hx_mem)⟩)
  have h2 : (cantorSetHomeomorphNatToBool.symm (j ⟨x + r / 2, hy_mem⟩)).1 = x + r / 2 :=
    congrArg Subtype.val
      (cantorSetHomeomorphNatToBool.symm_apply_apply ⟨x + r / 2, interior_subset (hball hy_mem)⟩)
  have heq : x = x + r / 2 :=
    h1.symm.trans ((congrArg (fun s ↦ (cantorSetHomeomorphNatToBool.symm s).1) hj_eq).trans h2)
  linarith

/-- **Example 2.6**: `(Cliq) ∧ ¬ (Borel 1) ∧ ¬ (Frag)` on the hereditarily Baire metric space `ℝ`
into `ℝ`. -/
theorem example_2_6 :
    TopologicalSpace.IsHereditarilyBaireSpace ℝ ∧
      ∃ f : ℝ → ℝ, IsCliquish f ∧ ¬ Descriptive.IsBaireOne f ∧ ¬ IsFragmentable f := by
  refine ⟨inferInstance, ?_⟩
  let e : cantorSet ≃ₜ (ℕ → Bool) := cantorSetHomeomorphNatToBool
  let A_C : Set cantorSet := e ⁻¹' cantorFinSuppSet
  let A : Set ℝ := (Subtype.val : cantorSet → ℝ) '' A_C
  let f : ℝ → ℝ := Set.indicator A 1
  have hcliq : IsCliquish f := by
    intro ε hε U hUo hUne
    have hdense_compl : Dense (cantorSetᶜ : Set ℝ) := by
      rw [← interior_compl_eq_empty_iff_dense, compl_compl]
      exact interior_cantorSet_eq_empty
    obtain ⟨x, hxU, hxc⟩ := hdense_compl.inter_open_nonempty U hUo hUne
    refine ⟨U ∩ cantorSetᶜ, inter_subset_left, hUo.inter isClosed_cantorSet.isOpen_compl,
      ⟨x, hxU, hxc⟩, ?_⟩
    have himg : f '' (U ∩ cantorSetᶜ) ⊆ {0} := by
      rintro _ ⟨y, ⟨_, hyc⟩, rfl⟩
      rw [mem_singleton_iff]
      refine Set.indicator_of_notMem (fun hyA ↦ hyc ?_) 1
      obtain ⟨z, _, rfl⟩ := hyA
      exact z.2
    exact (Metric.ediam_mono himg).trans_lt
      (by rw [Metric.ediam_singleton]; exact ENNReal.ofReal_pos.mpr hε)
  have hnot_b1 : ¬ Descriptive.IsBaireOne f := by
    intro hf
    let g : cantorSet → ℝ := cantorSet.domRestrict f
    have hg : Descriptive.IsBaireOne g := hf.domRestrict cantorSet
    have hpre : g ⁻¹' Set.Iio (1 / 2) = A_Cᶜ := by
      ext z
      simp only [g, domRestrict_apply, f, mem_preimage, mem_Iio, mem_compl_iff]
      by_cases hz : z ∈ A_C
      · have hzA : z.1 ∈ A := ⟨z, hz, rfl⟩
        simp [hz, Set.indicator_of_mem hzA]
        norm_num
      · have hzA : z.1 ∉ A := by
          rintro ⟨w, hw, hweq⟩
          exact hz (Subtype.ext hweq ▸ hw)
        simp [hz, Set.indicator_of_notMem hzA]
    have hFσ_compl : Descriptive.IsBoldfaceSigma0 2 A_Cᶜ := by
      rw [← hpre]
      exact hg (Set.Iio (1 / 2)) isOpen_Iio
    have hGδ : IsGδ A_C :=
      Descriptive.isBoldfacePi0_two_iff_isGδ.mp (Descriptive.isBoldfacePi0_iff.mpr hFσ_compl)
    have hAC_cnt : A_C.Countable := countable_cantorFinSuppSet.preimage e.injective
    have hAC_dense : Dense A_C := by
      rw [dense_iff_inter_open]
      intro W hWo hWne
      obtain ⟨s, hsW, hsE⟩ :=
        dense_cantorFinSuppSet.inter_open_nonempty (e '' W) (e.isOpenMap W hWo) (hWne.image e)
      obtain ⟨z, hzW, rfl⟩ := hsW
      exact ⟨z, hzW, hsE⟩
    have hACc_dense : Dense A_Cᶜ := by
      rw [dense_iff_inter_open]
      intro W hWo hWne
      obtain ⟨s, hsW, hsE⟩ :=
        dense_compl_cantorFinSuppSet.inter_open_nonempty (e '' W) (e.isOpenMap W hWo) (hWne.image e)
      obtain ⟨z, hzW, rfl⟩ := hsW
      exact ⟨z, hzW, hsE⟩
    have _ : Nonempty cantorSet := ⟨⟨0, zero_mem_cantorSet⟩⟩
    have _ : BaireSpace cantorSet := isClosed_cantorSet.baireSpace
    have hsingleton_nd : ∀ z : cantorSet, IsNowhereDense ({z} : Set cantorSet) := by
      intro z
      rw [isClosed_singleton.isNowhereDense_iff, eq_empty_iff_forall_notMem]
      intro w hw
      have hweq : w = z := mem_singleton_iff.mp (interior_subset hw)
      subst hweq
      by_cases hz : w ∈ A_C
      · obtain ⟨u, hu_int, huc⟩ :=
          hACc_dense.inter_open_nonempty (interior ({w} : Set cantorSet)) isOpen_interior ⟨w, hw⟩
        exact huc (mem_singleton_iff.mp (interior_subset hu_int) ▸ hz)
      · obtain ⟨u, hu_int, hu⟩ :=
          hAC_dense.inter_open_nonempty (interior ({w} : Set cantorSet)) isOpen_interior ⟨w, hw⟩
        exact hz (mem_singleton_iff.mp (interior_subset hu_int) ▸ hu)
    have hAC_meagre : IsMeagre A_C := by
      rcases A_C.eq_empty_or_nonempty with hemp | hne
      · rw [hemp]; exact IsMeagre.empty
      · obtain ⟨seq, hseq⟩ := hAC_cnt.exists_eq_range hne
        rw [hseq, ← Set.iUnion_singleton_eq_range]
        exact isMeagre_iUnion fun n ↦ (hsingleton_nd (seq n)).isMeagre
    obtain ⟨U₀, hU₀o, hGδ_eq⟩ := isGδ_iff_eq_iInter_nat.mp hGδ
    have hres : A_C ∈ residual cantorSet := by
      rw [hGδ_eq]
      refine countable_iInter_mem.mpr fun n ↦
        residual_of_dense_open (hU₀o n) (hAC_dense.mono (hGδ_eq ▸ iInter_subset U₀ n))
    have hres_both : (A_C ∩ A_Cᶜ) ∈ residual cantorSet := inter_mem hres hAC_meagre
    rw [inter_compl_self] at hres_both
    exact (dense_of_mem_residual hres_both).nonempty.ne_empty rfl
  exact ⟨f, hcliq, hnot_b1, fun hfrag ↦ hnot_b1 hfrag.isBaireOne⟩

/-- Every map out of `TopologicalSpace.SorgenfreyLine` into a pseudometric space is weakly
separated. -/
theorem isWeaklySeparated_of_sorgenfreyLine {Y : Type*} [PseudoMetricSpace Y]
    (f : TopologicalSpace.SorgenfreyLine → Y) : IsWeaklySeparated f := by
  intro ε hε
  refine ⟨fun x ↦ Set.Ico x (x + SorgenfreyLine.ofReal 1), fun x ↦ ?_, fun x y hxy hyx ↦ ?_⟩
  · have hlt : x < x + SorgenfreyLine.ofReal 1 := by
      rw [← SorgenfreyLine.toReal_lt_toReal, SorgenfreyLine.toReal_add,
        SorgenfreyLine.toReal_ofReal]
      linarith
    exact ⟨SorgenfreyLine.isOpen_Ico _ _, Set.left_mem_Ico.mpr hlt⟩
  · have heq : x = y := le_antisymm hyx.1 hxy.1
    rw [heq, dist_self]
    exact hε

/-- **Example 2.7**: `(WS) ∧ ¬ (Borel 1) ∧ ¬ (GLP) ∧ ¬ (PCP)` on the hereditarily Baire Sorgenfrey
line into the separable metric space `ℝ`. -/
theorem example_2_7 :
    TopologicalSpace.IsHereditarilyBaireSpace TopologicalSpace.SorgenfreyLine ∧
      SeparableSpace ℝ ∧
      ∃ f : TopologicalSpace.SorgenfreyLine → ℝ,
        IsWeaklySeparated f ∧ ¬ Descriptive.IsBaireOne f ∧ ¬ HasGLP f ∧ ¬ HasPCP f := by
  refine ⟨TopologicalSpace.SorgenfreyLine.instIsHereditarilyBaireSpace, inferInstance, ?_⟩
  let f : TopologicalSpace.SorgenfreyLine → ℝ :=
    Set.indicator TopologicalSpace.SorgenfreyLine.ratCastRange 1
  have hnot_b1 : ¬ Descriptive.IsBaireOne f := by
    intro hf
    have hpre_lt : f ⁻¹' Set.Iio (1 / 2) = TopologicalSpace.SorgenfreyLine.ratCastRangeᶜ := by
      ext x
      simp only [f, mem_preimage, mem_Iio, mem_compl_iff]
      by_cases hx : x ∈ TopologicalSpace.SorgenfreyLine.ratCastRange
      · simp [hx]
        norm_num
      · simp [hx]
    have hFσ_compl :
        Descriptive.IsBoldfaceSigma0 2 TopologicalSpace.SorgenfreyLine.ratCastRangeᶜ := by
      rw [← hpre_lt]
      exact hf (Set.Iio (1 / 2)) isOpen_Iio
    have hGδ : IsGδ TopologicalSpace.SorgenfreyLine.ratCastRange :=
      Descriptive.isBoldfacePi0_two_iff_isGδ.mp
        (Descriptive.isBoldfacePi0_iff.mpr hFσ_compl)
    exact TopologicalSpace.SorgenfreyLine.not_isGδ_ratCastRange hGδ
  have hnot_pcp : ¬ HasPCP f := by
    intro hpcp
    obtain ⟨⟨x, _⟩, hxcont⟩ := hpcp Set.univ isClosed_univ univ_nonempty
    have hcont : ContinuousAt f x := by
      have h := (continuousWithinAt_iff_continuousAt_domRestrict f (mem_univ x)).mpr hxcont
      rwa [continuousWithinAt_univ] at h
    obtain ⟨U, hball, hUo, hxU⟩ :=
      mem_nhds_iff.mp (Metric.tendsto_nhds.mp hcont (1 / 2) (by positivity))
    obtain ⟨q, hqU, hqQ⟩ :=
      TopologicalSpace.SorgenfreyLine.dense_ratCastRange.inter_open_nonempty U hUo ⟨x, hxU⟩
    obtain ⟨r, hrU, hrQc⟩ :=
      TopologicalSpace.SorgenfreyLine.dense_compl_ratCastRange.inter_open_nonempty U hUo ⟨x, hxU⟩
    have hfq : f q = 1 := Set.indicator_of_mem hqQ 1
    have hfr : f r = 0 := Set.indicator_of_notMem hrQc 1
    have h1 : dist (f q) (f x) < 1 / 2 := Metric.mem_ball.mp (hball hqU)
    have h2 : dist (f r) (f x) < 1 / 2 := Metric.mem_ball.mp (hball hrU)
    have htri : dist (f q) (f r) ≤ dist (f q) (f x) + dist (f r) (f x) :=
      dist_triangle_right _ _ _
    rw [hfq] at h1 htri
    rw [hfr] at h2 htri
    rw [Real.dist_eq, sub_zero, abs_one] at htri
    linarith
  exact ⟨f, isWeaklySeparated_of_sorgenfreyLine f, hnot_b1, fun hglp ↦ hnot_b1 hglp.isBaireOne,
    hnot_pcp⟩

/-- **Example 2.8**: Under Martin's Axiom and `¬ CH`, `(Borel 1) ∧ ¬ (LP)` for the identity map
from a separable uncountable metric space `X ⊆ ℝ` onto `Metric.DiscreteZeroOne X`. -/
theorem example_2_8
    (hma : Cardinal.MartinsAxiomFull.{0}) (hnc : ¬ Cardinal.ContinuumHypothesis) :
    ∃ X : Set ℝ, SeparableSpace X ∧ ¬ X.Countable ∧
      Descriptive.IsBaireOne (fun x : X ↦ Metric.DiscreteZeroOne.ofVal x) ∧
      ¬ HasLP (fun x : X ↦ Metric.DiscreteZeroOne.ofVal x) := by
  obtain ⟨X, hX_unc, hX_qSet⟩ :=
    Descriptive.exists_uncountable_qSet_real_of_martinsAxiomFull_not_ch hma hnc
  let f : X → Metric.DiscreteZeroOne X := Metric.DiscreteZeroOne.ofVal
  refine ⟨X, inferInstance, hX_unc, fun V _ ↦ hX_qSet (f ⁻¹' V), fun hlp ↦ ?_⟩
  obtain ⟨C, _, hCcov, hCdiam⟩ := hlp (1 / 2) (by positivity)
  have hC_subsingleton (n : ℕ) : (C n).Subsingleton := by
    intro x hx y hy
    by_contra hne
    have hfne : f x ≠ f y := fun h ↦ hne (congrArg Metric.DiscreteZeroOne.val h)
    have hed : edist (f x) (f y) ≤ ENNReal.ofReal (1 / 2) :=
      (Metric.edist_le_ediam_of_mem (mem_image_of_mem f hx) (mem_image_of_mem f hy)).trans
        (hCdiam n)
    rw [edist_dist, Metric.DiscreteZeroOne.dist_eq_one_of_ne hfne] at hed
    have hle : (1 : ℝ) ≤ 1 / 2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hed
    linarith
  have hX_cnt : X.Countable := by
    rw [← Set.countable_coe_iff, ← Set.countable_univ_iff, ← hCcov]
    exact Set.countable_iUnion fun n ↦ (hC_subsingleton n).countable
  exact hX_unc hX_cnt

/-- **Note after Example 2.8**: On any nonseparable pseudometric space `X`, the identity map
`id : X → X` is Baire class 1 (`Descriptive.IsBaireOne`) and does not satisfy `(LP)`. -/
theorem remark_2_9_nonseparable_id {X : Type*} [PseudoMetricSpace X] (hX : ¬ SeparableSpace X) :
    Descriptive.IsBaireOne (id : X → X) ∧ ¬ HasLP (id : X → X) := by
  classical
  refine ⟨continuous_id.isBaireOne, fun hlp ↦ hX ?_⟩
  rcases isEmpty_or_nonempty X with hEmpty | ⟨⟨x₀⟩⟩
  · exact ⟨∅, countable_empty, fun x ↦ hEmpty.elim x⟩
  choose C _ hCcov hCdiam using fun k : ℕ ↦ hlp (1 / ((k : ℝ) + 1)) (by positivity)
  let pick (k n : ℕ) : X := if h : (C k n).Nonempty then h.choose else x₀
  have hpick_mem (k n : ℕ) (hne : (C k n).Nonempty) : pick k n ∈ C k n := by
    dsimp only [pick]
    split_ifs
    exact hne.choose_spec
  refine ⟨Set.range (fun p : ℕ × ℕ ↦ pick p.1 p.2), Set.countable_range _, ?_⟩
  rw [Metric.dense_iff]
  intro x r hr
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hr
  obtain ⟨n, hxn⟩ := mem_iUnion.mp (hCcov k ▸ mem_univ x)
  refine ⟨pick k n, ?_, mem_range_self (k, n)⟩
  rw [Metric.mem_ball, dist_comm]
  have hed : edist x (pick k n) ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
    (Metric.edist_le_ediam_of_mem (mem_image_of_mem id hxn)
      (mem_image_of_mem id (hpick_mem k n ⟨x, hxn⟩))).trans (hCdiam k n)
  rw [edist_dist] at hed
  exact ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hed).trans_lt hk

end Examples

/-! ### Section 2.3: Baire and hereditarily Baire characterizations -/

section BaireCharacterizations

/-- **Lemma 2.9**: If `X` is not a Baire space, then there exist a nonempty
open set `U ⊆ X` and a fragmentable function `f : X → ℝ` with range contained in
`{1 / (n + 1) : n ∈ ℕ}` that has no point of continuity in `U`; moreover, if every open subset of
`X` is $F_\sigma$ (`Descriptive.IsBoldfaceSigma0 2`), then `f` has the Lebesgue property. -/
theorem lemma_2_9 {X : Type*} [TopologicalSpace X] (hX : ¬ BaireSpace X) :
    ∃ (U : Set X) (f : X → ℝ),
      IsOpen U ∧ U.Nonempty ∧ IsFragmentable f ∧ (∀ x ∈ U, ¬ ContinuousAt f x) ∧
      Set.range f ⊆ Set.range (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) ∧
      ((∀ W : Set X, IsOpen W → Descriptive.IsBoldfaceSigma0 2 W) → HasLP f) := by
  classical
  have hexU : ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ IsMeagre U := by
    by_contra! hall
    exact hX (baireSpace_iff_forall_isOpen_nonempty_not_isMeagre.mpr hall)
  obtain ⟨U, hUo, hUne, hUmeagre⟩ := hexU
  obtain ⟨S, hSnd, hScnt, hUsubS⟩ := isMeagre_iff_countable_union_isNowhereDense.mp hUmeagre
  have hSne : S.Nonempty := by
    rcases S.eq_empty_or_nonempty with rfl | hne
    · obtain ⟨x, hxU⟩ := hUne
      exact False.elim (by simpa using hUsubS hxU)
    · exact hne
  obtain ⟨g, rfl⟩ := hScnt.exists_eq_range hSne
  let K : ℕ → Set X := fun n ↦ ⋃ k ∈ Finset.range (n + 1), closure (g k)
  have hKc (n : ℕ) : IsClosed (K n) := isClosed_biUnion_finset fun _ _ ↦ isClosed_closure
  have hKnd (n : ℕ) : IsNowhereDense (K n) := by
    dsimp only [K]
    induction n with
    | zero =>
      simpa using (hSnd (g 0) (mem_range_self 0)).closure
    | succ m ih =>
      have heq : (⋃ k ∈ Finset.range (m + 1 + 1), closure (g k)) =
          (⋃ k ∈ Finset.range (m + 1), closure (g k)) ∪ closure (g (m + 1)) := by
        simp [Finset.range_add_one, union_comm]
      rw [heq]
      exact ih.union (hSnd (g (m + 1)) (mem_range_self (m + 1))).closure
  let F : ℕ → Set X := fun n ↦ K n ∩ U
  have hF_mono : Monotone F := by
    intro m n hmn
    refine inter_subset_inter_left U fun z hz ↦ ?_
    obtain ⟨k, hk, hzk⟩ := mem_iUnion₂.mp hz
    exact mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr
      ((Finset.mem_range.mp hk).trans_le (Nat.add_le_add_right hmn 1)), hzk⟩
  have hF_nd (n : ℕ) : IsNowhereDense (F n) := (hKnd n).mono inter_subset_left
  have hF_cov : (⋃ n : ℕ, F n) = U := by
    ext x
    simp only [F, K, mem_iUnion, Finset.mem_range, mem_inter_iff]
    refine ⟨fun ⟨_, _, hxU⟩ ↦ hxU, fun hxU ↦ ?_⟩
    obtain ⟨_, ⟨n, rfl⟩, hxn⟩ := mem_sUnion.mp (hUsubS hxU)
    exact ⟨n, ⟨n, Nat.lt_succ_self n, subset_closure hxn⟩, hxU⟩
  have hU_sdiff_open (n : ℕ) : IsOpen (U \ F n) := by
    have heq : U \ F n = U ∩ (K n)ᶜ := by
      ext z; simp [F]
    rw [heq]
    exact hUo.inter (hKc n).isOpen_compl
  have hex_idx (x : X) (hxU : x ∈ U) : ∃ n : ℕ, x ∈ F n :=
    mem_iUnion.mp (hF_cov ▸ hxU)
  let idx (x : X) : ℕ := if hx : x ∈ U then Nat.find (hex_idx x hx) else 0
  have hidx_eq_find (x : X) (hxU : x ∈ U) : idx x = Nat.find (hex_idx x hxU) := by
    dsimp only [idx]
    split_ifs
    rfl
  let f : X → ℝ := fun x ↦ 1 / ((idx x : ℝ) + 1)
  have hf_mem_F (x : X) (hxU : x ∈ U) : x ∈ F (idx x) := by
    rw [hidx_eq_find x hxU]
    exact Nat.find_spec (hex_idx x hxU)
  have hf_not_lt (x : X) (hxU : x ∈ U) {k : ℕ} (hk : k < idx x) : x ∉ F k := by
    rw [hidx_eq_find x hxU] at hk
    exact Nat.find_min (hex_idx x hxU) hk
  have hf_outside (x : X) (hxU : x ∉ U) : f x = 1 := by
    simp [f, idx, hxU]
  have hf_F0 (x : X) (hx0 : x ∈ F 0) : f x = 1 := by
    have hxU : x ∈ U := hx0.2
    have hidx0 : idx x = 0 := Nat.eq_zero_of_not_pos fun hpos ↦ hf_not_lt x hxU hpos hx0
    simp [f, hidx0]
  have hf_layer (n : ℕ) (x : X) (hxFn : x ∈ F (n + 1)) (hxNot : x ∉ F n) :
      f x = 1 / (((n + 1 : ℕ) : ℝ) + 1) := by
    have hxU : x ∈ U := hxFn.2
    have hle : idx x ≤ n + 1 := by
      rw [hidx_eq_find x hxU]; exact Nat.find_le hxFn
    have hgt : n < idx x := by
      by_contra! hle'
      exact hxNot (hF_mono hle' (hf_mem_F x hxU))
    have heq : idx x = n + 1 := by omega
    simp [f, heq]
  have hf_tail (k : ℕ) (x : X) (hxU : x ∈ U) (hxNot : x ∉ F k) :
      0 < f x ∧ f x ≤ 1 / ((k : ℝ) + 2) := by
    refine ⟨by positivity, ?_⟩
    have hgt : k < idx x := by
      by_contra! hle
      exact hxNot (hF_mono hle (hf_mem_F x hxU))
    have hge : (k : ℝ) + 2 ≤ (idx x : ℝ) + 1 := by exact_mod_cast (by omega : k + 2 ≤ idx x + 1)
    exact one_div_le_one_div_of_le (by positivity) hge
  refine ⟨U, f, hUo, hUne, ?_, ?_, fun _ ⟨x, hx⟩ ↦ ⟨idx x, hx⟩, ?_⟩
  · -- IsFragmentable f
    intro ε hε C hCc hCne
    by_cases hCU : (C ∩ U).Nonempty
    · by_cases hcov : ∃ k : ℕ, C ∩ U ⊆ F k
      · let k₀ := Nat.find hcov
        have hk₀_sub : C ∩ U ⊆ F k₀ := Nat.find_spec hcov
        rcases Nat.eq_zero_or_pos k₀ with hk₀0 | hk₀pos
        · refine ⟨U, hUo, by simpa [inter_comm] using hCU, ?_⟩
          have himg : f '' (U ∩ C) ⊆ {1} := by
            rintro _ ⟨x, ⟨hxU, hxC⟩, rfl⟩
            rw [mem_singleton_iff]
            exact hf_F0 x (hk₀0 ▸ hk₀_sub ⟨hxC, hxU⟩)
          exact (Metric.ediam_mono himg).trans_lt
            (by rw [Metric.ediam_singleton]; exact ENNReal.ofReal_pos.mpr hε)
        · obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hk₀pos.ne'
          have hnot_sub : ¬ (C ∩ U ⊆ F m) := Nat.find_min hcov (by omega)
          obtain ⟨x₀, ⟨hx₀C, hx₀U⟩, hx₀Not⟩ := Set.not_subset.mp hnot_sub
          refine ⟨U \ F m, hU_sdiff_open m, ⟨x₀, ⟨hx₀U, hx₀Not⟩, hx₀C⟩, ?_⟩
          have himg : f '' ((U \ F m) ∩ C) ⊆ {1 / (((m + 1 : ℕ) : ℝ) + 1)} := by
            rintro _ ⟨x, ⟨⟨hxU, hxNot⟩, hxC⟩, rfl⟩
            rw [mem_singleton_iff]
            exact hf_layer m x ((hm_eq ▸ hk₀_sub) ⟨hxC, hxU⟩) hxNot
          exact (Metric.ediam_mono himg).trans_lt
            (by rw [Metric.ediam_singleton]; exact ENNReal.ofReal_pos.mpr hε)
      · push Not at hcov
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
        obtain ⟨x₀, ⟨hx₀C, hx₀U⟩, hx₀Not⟩ := Set.not_subset.mp (hcov k)
        refine ⟨U \ F k, hU_sdiff_open k, ⟨x₀, ⟨hx₀U, hx₀Not⟩, hx₀C⟩,
          ediam_lt_of_forall_dist_lt hε ?_⟩
        rintro _ ⟨x, ⟨⟨hxU, hxNot⟩, _⟩, rfl⟩ _ ⟨y, ⟨⟨hyU, hyNot⟩, _⟩, rfl⟩
        have hx_b := hf_tail k x hxU hxNot
        have hy_b := hf_tail k y hyU hyNot
        have h1 : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 / ((k : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith
    · refine ⟨Set.univ, isOpen_univ, by simpa using hCne, ?_⟩
      have himg : f '' (Set.univ ∩ C) ⊆ {1} := by
        rintro _ ⟨x, ⟨_, hxC⟩, rfl⟩
        rw [mem_singleton_iff]
        exact hf_outside x fun hxU ↦ hCU ⟨x, hxC, hxU⟩
      exact (Metric.ediam_mono himg).trans_lt
        (by rw [Metric.ediam_singleton]; exact ENNReal.ofReal_pos.mpr hε)
  · -- ∀ x ∈ U, ¬ ContinuousAt f x
    intro x hxU hcont
    let n := idx x
    have hfx : f x = 1 / ((n : ℝ) + 1) := rfl
    let r : ℝ := 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))
    have hr : 0 < r := by positivity
    obtain ⟨W, hball, hWo, hxW⟩ := mem_nhds_iff.mp (Metric.tendsto_nhds.mp hcont r hr)
    have hWU_sub : W ∩ U ⊆ F n := by
      intro y ⟨hyW, hyU⟩
      have hdist : |f y - f x| < r := Metric.mem_ball.mp (hball hyW)
      have hidx_eq : idx y = n := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : (idx y : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : idx y + 1 ≤ n)
          have h1 : 1 / ((n : ℝ) + 1) + r ≤ 1 / (n : ℝ) := by
            dsimp only [r]
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
            have hdiff : 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) = 1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
              field_simp; ring
            have hle' : 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) ≤ 1 / ((n : ℝ) * ((n : ℝ) + 1)) :=
              one_div_le_one_div_of_le (by positivity) (by nlinarith)
            linarith
          have h2 : 1 / (n : ℝ) ≤ f y :=
            one_div_le_one_div_of_le (by positivity) hle
          rw [abs_lt, hfx] at hdist
          linarith
        · have hge : (n : ℝ) + 2 ≤ (idx y : ℝ) + 1 := by
            exact_mod_cast (by omega : n + 2 ≤ idx y + 1)
          have h1 : f y ≤ 1 / ((n : ℝ) + 2) :=
            one_div_le_one_div_of_le (by positivity) hge
          have hdiff : 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) = r := by
            dsimp only [r]; field_simp; ring
          rw [abs_lt, hfx] at hdist
          linarith
      exact hidx_eq ▸ hf_mem_F y hyU
    have hx_int : x ∈ interior (closure (F n)) :=
      interior_maximal (hWU_sub.trans subset_closure) (hWo.inter hUo) ⟨hxW, hxU⟩
    rw [hF_nd n] at hx_int
    exact hx_int
  · -- (∀ W, IsOpen W → IsBoldfaceSigma0 2 W) → HasLP f
    intro hopen_Fσ ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    have hF0_eq : F 0 = U ∩ K 0 := inter_comm _ _
    have hF0_Fσ : Descriptive.IsBoldfaceSigma0 2 (F 0 ∪ Uᶜ) := by
      rw [hF0_eq]
      exact ((hopen_Fσ U hUo).inter
        (Descriptive.isBoldfacePi0_one_iff.mpr (hKc 0)).isBoldfaceSigma0_succ).union
        (Descriptive.isBoldfacePi0_one_iff.mpr hUo.isClosed_compl).isBoldfaceSigma0_succ
    have hlayer_Fσ (m : ℕ) : Descriptive.IsBoldfaceSigma0 2 (F (m + 1) \ F m) := by
      have heq : F (m + 1) \ F m = (U \ F m) ∩ K (m + 1) := by
        ext z; simp [F]; tauto
      rw [heq]
      exact (hopen_Fσ (U \ F m) (hU_sdiff_open m)).inter
        (Descriptive.isBoldfacePi0_one_iff.mpr (hKc (m + 1))).isBoldfaceSigma0_succ
    have htail_Fσ : Descriptive.IsBoldfaceSigma0 2 (U \ F N) := hopen_Fσ (U \ F N) (hU_sdiff_open N)
    let piece : ℕ → Set X := fun i ↦
      if i = 0 then F 0 ∪ Uᶜ
      else if i ≤ N then F i \ F (i - 1)
      else U \ F N
    have hpiece_Fσ (i : ℕ) : Descriptive.IsBoldfaceSigma0 2 (piece i) := by
      dsimp only [piece]
      split_ifs with h0 hle
      · exact hF0_Fσ
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
        simpa using hlayer_Fσ m
      · exact htail_Fσ
    have hpiece_diam (i : ℕ) : Metric.ediam (f '' piece i) ≤ ENNReal.ofReal ε := by
      dsimp only [piece]
      split_ifs with h0 hle
      · have himg : f '' (F 0 ∪ Uᶜ) ⊆ {1} := by
          rintro _ ⟨x, hx0 | hxc, rfl⟩
          · exact mem_singleton_iff.mpr (hf_F0 x hx0)
          · exact mem_singleton_iff.mpr (hf_outside x hxc)
        exact (Metric.ediam_mono himg).trans
          (by rw [Metric.ediam_singleton]; exact zero_le)
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
        have himg : f '' (F (m + 1) \ F m) ⊆ {1 / (((m + 1 : ℕ) : ℝ) + 1)} := by
          rintro _ ⟨x, ⟨hx1, hx0⟩, rfl⟩
          exact mem_singleton_iff.mpr (hf_layer m x hx1 hx0)
        exact (Metric.ediam_mono himg).trans
          (by rw [Metric.ediam_singleton]; exact zero_le)
      · refine Metric.ediam_le_of_forall_dist_le fun y₁ hy₁ y₂ hy₂ ↦ ?_
        obtain ⟨x₁, ⟨hx₁U, hx₁Not⟩, rfl⟩ := hy₁
        obtain ⟨x₂, ⟨hx₂U, hx₂Not⟩, rfl⟩ := hy₂
        have hb₁ := hf_tail N x₁ hx₁U hx₁Not
        have hb₂ := hf_tail N x₂ hx₂U hx₂Not
        have h1 : (1 : ℝ) / ((N : ℝ) + 2) ≤ 1 / ((N : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        rw [Real.dist_eq, abs_le]
        constructor <;> linarith
    have hpiece_cov : (⋃ i : ℕ, piece i) = Set.univ := by
      ext x
      simp only [mem_iUnion, mem_univ, iff_true]
      by_cases hxU : x ∈ U
      · by_cases hxFN : x ∈ F N
        · have hx0 : x ∈ F (idx x) := hf_mem_F x hxU
          by_cases hidx0 : idx x = 0
          · refine ⟨0, ?_⟩
            simp [piece, hidx0 ▸ hx0]
          · have hidx_le : idx x ≤ N := by
              rw [hidx_eq_find x hxU]; exact Nat.find_le hxFN
            refine ⟨idx x, ?_⟩
            simp only [piece, hidx0, ↓reduceIte, hidx_le]
            refine ⟨hx0, fun hprev ↦ ?_⟩
            exact hf_not_lt x hxU (Nat.sub_lt (Nat.pos_of_ne_zero hidx0) zero_lt_one) hprev
        · refine ⟨N + 1, ?_⟩
          have hnle : ¬ N + 1 ≤ N := Nat.not_succ_le_self N
          simp [piece, hnle, hxU, hxFN]
      · refine ⟨0, ?_⟩
        simp [piece, hxU]
    choose C hCc hCeq using fun i : ℕ ↦
      Descriptive.isBoldfaceSigma0_two_iff_exists_isClosed.mp (hpiece_Fσ i)
    let e : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
    refine ⟨fun m ↦ C (e m).1 (e m).2, fun m ↦ hCc (e m).1 (e m).2, ?_, fun m ↦ ?_⟩
    · ext x
      simp only [mem_iUnion, mem_univ, iff_true]
      obtain ⟨i, hxi⟩ := mem_iUnion.mp (hpiece_cov ▸ mem_univ x)
      obtain ⟨j, hxj⟩ := mem_iUnion.mp (hCeq i ▸ hxi)
      exact ⟨e.symm (i, j), by simpa using hxj⟩
    · exact (Metric.ediam_mono (image_mono
        (hCeq (e m).1 ▸ subset_iUnion (C (e m).1) (e m).2))).trans (hpiece_diam (e m).1)

/-- Perfectly normal specialization of `lemma_2_9`. -/
theorem lemma_2_9_perfectlyNormal {X : Type*} [TopologicalSpace X] [PerfectlyNormalSpace X]
    (hX : ¬ BaireSpace X) :
    ∃ (U : Set X) (f : X → ℝ),
      IsOpen U ∧ U.Nonempty ∧ IsFragmentable f ∧ (∀ x ∈ U, ¬ ContinuousAt f x) ∧
      Set.range f ⊆ Set.range (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) ∧ HasLP f := by
  obtain ⟨U, f, hUo, hUne, hfrag, hnocont, hrange, hlp⟩ := lemma_2_9 hX
  exact ⟨U, f, hUo, hUne, hfrag, hnocont, hrange, hlp fun _ hW ↦ hW.isBoldfaceSigma0_two⟩

/-- **Proposition 2.10**: A topological space `X` is a Baire space if
and only if every cliquish `f : X → ℝ` is pointwise discontinuous (`HasPWD f`), and (when open
subsets of `X` are $F_\sigma$) if and only if every `f : X → ℝ` with `(LP)` is pointwise
discontinuous. -/
theorem proposition_2_10 (X : Type*) [TopologicalSpace X] :
    (BaireSpace X ↔ ∀ f : X → ℝ, IsCliquish f → HasPWD f) ∧
    ((∀ W : Set X, IsOpen W → Descriptive.IsBoldfaceSigma0 2 W) →
      (BaireSpace X ↔ ∀ f : X → ℝ, HasLP f → HasPWD f)) := by
  refine ⟨⟨fun hB f hf ↦ @IsCliquish.hasPWD X ℝ _ _ hB f hf, fun h ↦ ?_⟩,
    fun hopen_Fσ ↦ ⟨fun hB f hf ↦ @IsCliquish.hasPWD X ℝ _ _ hB f hf.hasGLP.isCliquish,
      fun h ↦ ?_⟩⟩
  · by_contra hnotB
    obtain ⟨U, f, hUo, hUne, hfrag, hnocont, -, -⟩ := lemma_2_9 hnotB
    obtain ⟨x, hxU, hxcont⟩ :=
      (hasPWD_iff_dense_continuousAt.mp (h f hfrag.isCliquish)).inter_open_nonempty U hUo hUne
    exact hnocont x hxU hxcont
  · by_contra hnotB
    obtain ⟨U, f, hUo, hUne, -, hnocont, -, hlp⟩ := lemma_2_9 hnotB
    obtain ⟨x, hxU, hxcont⟩ :=
      (hasPWD_iff_dense_continuousAt.mp (h f (hlp hopen_Fσ))).inter_open_nonempty U hUo hUne
    exact hnocont x hxU hxcont

/-- Perfectly normal specialization of `proposition_2_10`. -/
theorem proposition_2_10_perfectlyNormal (X : Type*) [TopologicalSpace X]
    [PerfectlyNormalSpace X] :
    (BaireSpace X ↔ ∀ f : X → ℝ, IsCliquish f → HasPWD f) ∧
    (BaireSpace X ↔ ∀ f : X → ℝ, HasLP f → HasPWD f) :=
  ⟨(proposition_2_10 X).1, (proposition_2_10 X).2 fun _ hW ↦ hW.isBoldfaceSigma0_two⟩

/-- **Proposition 2.11**: A topological space `X` is hereditarily Baire
if and only if every fragmentable `f : X → ℝ` has `(PCP)`, and (when open subsets of `X` are
$F_\sigma$) if and only if every `f : X → ℝ` with `(LP)` has `(PCP)`. -/
theorem proposition_2_11 (X : Type*) [TopologicalSpace X] :
    (TopologicalSpace.IsHereditarilyBaireSpace X ↔ ∀ f : X → ℝ, IsFragmentable f → HasPCP f) ∧
    ((∀ W : Set X, IsOpen W → Descriptive.IsBoldfaceSigma0 2 W) →
      (TopologicalSpace.IsHereditarilyBaireSpace X ↔ ∀ f : X → ℝ, HasLP f → HasPCP f)) := by
  classical
  have hcounter :
      (¬ TopologicalSpace.IsHereditarilyBaireSpace X) →
        ∃ g : X → ℝ, IsFragmentable g ∧ ¬ HasPCP g ∧
          ((∀ W : Set X, IsOpen W → Descriptive.IsBoldfaceSigma0 2 W) → HasLP g) := by
    intro hnotHB
    rw [TopologicalSpace.isHereditarilyBaireSpace_iff] at hnotHB
    push Not at hnotHB
    obtain ⟨F, hFc, hFnotB⟩ := hnotHB
    obtain ⟨U_F, f, hUFo, hUFne, hffrag, hfnocont, hfrange, hflp⟩ := lemma_2_9 hFnotB
    let g : X → ℝ := fun x ↦ if hx : x ∈ F then f ⟨x, hx⟩ else 1
    have hg_eq_F (x : F) : g x.1 = f x := by
      dsimp only [g]
      split_ifs with hx
      · rfl
      · exact False.elim (hx x.2)
    have hg_not_F (x : X) (hxFc : x ∈ Fᶜ) : g x = 1 := by
      dsimp only [g]
      exact dite_eq_right_iff.mpr fun hxF ↦ False.elim (hxFc hxF)
    have hg_frag : IsFragmentable g := by
      intro ε hε C hCc hCne
      by_cases hCFc : (C ∩ Fᶜ).Nonempty
      · refine ⟨Fᶜ, hFc.isOpen_compl, by simpa [inter_comm] using hCFc, ?_⟩
        have himg : g '' (Fᶜ ∩ C) ⊆ {1} := by
          rintro _ ⟨x, ⟨hxFc, _⟩, rfl⟩
          exact mem_singleton_iff.mpr (hg_not_F x hxFc)
        exact (Metric.ediam_mono himg).trans_lt
          (by rw [Metric.ediam_singleton]; exact ENNReal.ofReal_pos.mpr hε)
      · have hC_sub_F : C ⊆ F := fun x hxC ↦ by
          by_contra hxF
          exact hCFc ⟨x, hxC, hxF⟩
        let C_F : Set F := (Subtype.val : F → X) ⁻¹' C
        have hCFc' : IsClosed C_F := hCc.preimage continuous_subtype_val
        have hCFne : C_F.Nonempty :=
          let ⟨x, hxC⟩ := hCne
          ⟨⟨x, hC_sub_F hxC⟩, hxC⟩
        obtain ⟨W_F, hWFo, hWFne, hdiam⟩ := hffrag ε hε C_F hCFc' hCFne
        obtain ⟨G, hGo, hGeq⟩ := isOpen_induced_iff.mp hWFo
        refine ⟨G, hGo, ?_, ?_⟩
        · obtain ⟨⟨x, hxF⟩, hxWF, hxC⟩ := hWFne
          have hxG : x ∈ G := (Set.ext_iff.mp hGeq ⟨x, hxF⟩).mpr hxWF
          exact ⟨x, hxG, hxC⟩
        · have himg : g '' (G ∩ C) = f '' (W_F ∩ C_F) := by
            ext y
            simp only [mem_image, mem_inter_iff, Subtype.exists, C_F, mem_preimage]
            constructor
            · rintro ⟨x, ⟨hxG, hxC⟩, hgx⟩
              have hxF : x ∈ F := hC_sub_F hxC
              have hxWF : (⟨x, hxF⟩ : F) ∈ W_F := (Set.ext_iff.mp hGeq ⟨x, hxF⟩).mp hxG
              exact ⟨x, hxF, ⟨hxWF, hxC⟩, (hg_eq_F ⟨x, hxF⟩).symm.trans hgx⟩
            · rintro ⟨x, hxF, ⟨hxWF, hxC⟩, hfx⟩
              have hxG : x ∈ G := (Set.ext_iff.mp hGeq ⟨x, hxF⟩).mpr hxWF
              exact ⟨x, ⟨hxG, hxC⟩, (hg_eq_F ⟨x, hxF⟩).trans hfx⟩
          rw [himg]
          exact hdiam
    have hg_not_pcp : ¬ HasPCP g := by
      intro hpcp
      obtain ⟨G, hGo, hGeq⟩ := isOpen_induced_iff.mp hUFo
      let U_X : Set X := (Subtype.val : F → X) '' U_F
      have hUX_eq : U_X = G ∩ F := by
        ext x
        simp only [U_X, mem_image, Subtype.exists, mem_inter_iff]
        rw [← hGeq]
        exact ⟨fun ⟨y, hyF, hyWF, hyx⟩ ↦ hyx ▸ ⟨hyWF, hyF⟩,
          fun ⟨hyWF, hyF⟩ ↦ ⟨x, hyF, hyWF, rfl⟩⟩
      let K : Set X := closure U_X
      have hKc : IsClosed K := isClosed_closure
      have hKne : K.Nonempty := (hUFne.image _).mono subset_closure
      have hK_sub_F : K ⊆ F := closure_minimal (Subtype.coe_image_subset F U_F) hFc
      obtain ⟨⟨z, hzK⟩, hzcont⟩ := hpcp K hKc hKne
      have hzF : z ∈ F := hK_sub_F hzK
      obtain ⟨n, hn_eq⟩ := hfrange (mem_range_self (⟨z, hzF⟩ : F))
      have hgz : g z = 1 / ((n : ℝ) + 1) := (hg_eq_F ⟨z, hzF⟩).trans hn_eq.symm
      let r : ℝ := 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))
      have hr : 0 < r := by positivity
      have hzcont_within : ContinuousWithinAt g K z :=
        (continuousWithinAt_iff_continuousAt_domRestrict g hzK).mpr hzcont
      obtain ⟨V₀, hV₀o, hzV₀, hV₀sub⟩ :=
        mem_nhdsWithin.mp (Metric.tendsto_nhds.mp hzcont_within r hr)
      obtain ⟨w, hwV₀, hwUX⟩ := mem_closure_iff.mp hzK V₀ hV₀o hzV₀
      have hwGF : w ∈ G ∩ F := hUX_eq ▸ hwUX
      have hwUF : (⟨w, hwGF.2⟩ : F) ∈ U_F := (Set.ext_iff.mp hGeq ⟨w, hwGF.2⟩).mp hwGF.1
      have hconst_nbhd : ∀ u : F, u ∈ (Subtype.val : F → X) ⁻¹' V₀ ∩ U_F →
          f u = 1 / ((n : ℝ) + 1) := by
        rintro ⟨u, huF⟩ ⟨huV₀, huUF⟩
        have huUX : u ∈ U_X := ⟨⟨u, huF⟩, huUF, rfl⟩
        have huK : u ∈ K := subset_closure huUX
        have hdist : |g u - g z| < r := Metric.mem_ball.mp (hV₀sub ⟨huV₀, huK⟩)
        obtain ⟨m, hm_eq⟩ := hfrange (mem_range_self (⟨u, huF⟩ : F))
        have hfu : f ⟨u, huF⟩ = 1 / ((m : ℝ) + 1) := hm_eq.symm
        have hgu : g u = 1 / ((m : ℝ) + 1) := (hg_eq_F ⟨u, huF⟩).trans hfu
        have hmn : m = n := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hle : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ n)
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
            have h1 : 1 / ((n : ℝ) + 1) + r ≤ 1 / (n : ℝ) := by
              dsimp only [r]
              have hdiff : 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) = 1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
                field_simp; ring
              have hle' : 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) ≤ 1 / ((n : ℝ) * ((n : ℝ) + 1)) :=
                one_div_le_one_div_of_le (by positivity) (by nlinarith)
              linarith
            have h2 : 1 / (n : ℝ) ≤ 1 / ((m : ℝ) + 1) :=
              one_div_le_one_div_of_le (by positivity) hle
            rw [abs_lt, hgu, hgz] at hdist
            linarith
          · have hge : (n : ℝ) + 2 ≤ (m : ℝ) + 1 := by exact_mod_cast (by omega : n + 2 ≤ m + 1)
            have h1 : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 2) :=
              one_div_le_one_div_of_le (by positivity) hge
            have hdiff : 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) = r := by
              dsimp only [r]; field_simp; ring
            rw [abs_lt, hgu, hgz] at hdist
            linarith
        rw [hfu, hmn]
      have hfw : f ⟨w, hwGF.2⟩ = 1 / ((n : ℝ) + 1) := hconst_nbhd ⟨w, hwGF.2⟩ ⟨hwV₀, hwUF⟩
      have hnhds_w : (Subtype.val : F → X) ⁻¹' V₀ ∩ U_F ∈ 𝓝 (⟨w, hwGF.2⟩ : F) :=
        ((hV₀o.preimage continuous_subtype_val).inter hUFo).mem_nhds ⟨hwV₀, hwUF⟩
      have hf_ev : f =ᶠ[𝓝 (⟨w, hwGF.2⟩ : F)] fun _ ↦ 1 / ((n : ℝ) + 1) :=
        Filter.mem_of_superset hnhds_w fun u hu ↦ hconst_nbhd u hu
      have hw_cont : ContinuousAt f ⟨w, hwGF.2⟩ := by
        rw [ContinuousAt, hfw]
        exact tendsto_const_nhds.congr' (hf_ev.mono fun _ h ↦ h.symm)
      exact hfnocont ⟨w, hwGF.2⟩ hwUF hw_cont
    refine ⟨g, hg_frag, hg_not_pcp, fun hopen_Fσ ↦ ?_⟩
    have hopen_F : ∀ W_F : Set F, IsOpen W_F → Descriptive.IsBoldfaceSigma0 2 W_F := by
      intro W_F hWFo
      obtain ⟨W, hWo, rfl⟩ := isOpen_induced_iff.mp hWFo
      exact (hopen_Fσ W hWo).preimage continuous_subtype_val
    have hflp' : HasLP f := hflp hopen_F
    intro ε hε
    obtain ⟨C_F, hCFc, hCFcov, hCFdiam⟩ := hflp' ε hε
    obtain ⟨D, hDc, hFc_eq⟩ := Descriptive.isBoldfaceSigma0_two_iff_exists_isClosed.mp
      (hopen_Fσ Fᶜ hFc.isOpen_compl)
    let e : ℕ ≃ ℕ ⊕ ℕ := (Equiv.natSumNatEquivNat).symm
    let C : ℕ → Set X := fun n ↦
      match e n with
      | Sum.inl k => (Subtype.val : F → X) '' C_F k
      | Sum.inr k => D k
    refine ⟨C, fun n ↦ ?_, ?_, fun n ↦ ?_⟩
    · dsimp only [C]
      cases e n with
      | inl k => exact hFc.isClosedEmbedding_subtypeVal.isClosedMap _ (hCFc k)
      | inr k => exact hDc k
    · ext x
      simp only [mem_iUnion, mem_univ, iff_true, C]
      by_cases hxF : x ∈ F
      · obtain ⟨k, hxk⟩ := mem_iUnion.mp (hCFcov ▸ mem_univ (⟨x, hxF⟩ : F))
        refine ⟨e.symm (Sum.inl k), ?_⟩
        simp only [Equiv.apply_symm_apply]
        exact ⟨⟨x, hxF⟩, hxk, rfl⟩
      · have hxFc : x ∈ Fᶜ := hxF
        rw [hFc_eq] at hxFc
        obtain ⟨k, hxk⟩ := mem_iUnion.mp hxFc
        refine ⟨e.symm (Sum.inr k), ?_⟩
        simp only [Equiv.apply_symm_apply]
        exact hxk
    · dsimp only [C]
      cases e n with
      | inl k =>
        have himg : g '' ((Subtype.val : F → X) '' C_F k) = f '' C_F k := by
          ext y
          simp only [mem_image, exists_exists_and_eq_and]
          exact exists_congr fun x ↦ and_congr_right fun _ ↦ by rw [hg_eq_F x]
        rw [himg]
        exact hCFdiam k
      | inr k =>
        have himg : g '' D k ⊆ {1} := by
          rintro _ ⟨x, hxD, rfl⟩
          have hxFc : x ∈ Fᶜ := hFc_eq.symm.subset (mem_iUnion.mpr ⟨k, hxD⟩)
          exact mem_singleton_iff.mpr (hg_not_F x hxFc)
        exact (Metric.ediam_mono himg).trans (by rw [Metric.ediam_singleton]; exact zero_le)
  refine ⟨⟨fun hHB f hf ↦ hf.hasPCP hHB, fun h ↦ ?_⟩,
    fun hopen_Fσ ↦ ⟨fun hHB f hf ↦ hf.hasGLP.isFragmentable hHB |>.hasPCP hHB, fun h ↦ ?_⟩⟩
  · by_contra hnotHB
    obtain ⟨g, hg_frag, hg_not_pcp, -⟩ := hcounter hnotHB
    exact hg_not_pcp (h g hg_frag)
  · by_contra hnotHB
    obtain ⟨g, -, hg_not_pcp, hg_lp⟩ := hcounter hnotHB
    exact hg_not_pcp (h g (hg_lp hopen_Fσ))

/-- Perfectly normal specialization of `proposition_2_11`. -/
theorem proposition_2_11_perfectlyNormal (X : Type*) [TopologicalSpace X]
    [PerfectlyNormalSpace X] :
    (TopologicalSpace.IsHereditarilyBaireSpace X ↔ ∀ f : X → ℝ, IsFragmentable f → HasPCP f) ∧
    (TopologicalSpace.IsHereditarilyBaireSpace X ↔ ∀ f : X → ℝ, HasLP f → HasPCP f) :=
  ⟨(proposition_2_11 X).1, (proposition_2_11 X).2 fun _ hW ↦ hW.isBoldfaceSigma0_two⟩

/-- **Corollary 2.12**: A pseudometric space `X` is hereditarily Baire if and
only if every Baire-class-1 map `f : X → ℝ` has the point of continuity property `(PCP)`. -/
theorem corollary_2_12 (X : Type*) [PseudoMetricSpace X] :
    TopologicalSpace.IsHereditarilyBaireSpace X ↔
      ∀ f : X → ℝ, Descriptive.IsBaireOne f → HasPCP f :=
  ⟨fun hHB _ hf ↦ hasPCP_of_isBaireOne hHB hf, fun h ↦
    (proposition_2_11_perfectlyNormal X).2.mpr fun f hlp ↦ h f hlp.isBaireOne⟩

/-- **Remark 2.13**: In the additional assertions of `lemma_2_9` and `proposition_2_11`, assuming
only that every open subset of `X` is $F_\sigma$ (`Descriptive.IsBoldfaceSigma0 2`) suffices in
place of `[PerfectlyNormalSpace X]`. -/
theorem remark_2_13 (X : Type*) [TopologicalSpace X]
    (hopen_Fσ : ∀ W : Set X, IsOpen W → Descriptive.IsBoldfaceSigma0 2 W) :
    ((¬ BaireSpace X) →
      ∃ (U : Set X) (f : X → ℝ),
        IsOpen U ∧ U.Nonempty ∧ IsFragmentable f ∧ (∀ x ∈ U, ¬ ContinuousAt f x) ∧
        Set.range f ⊆ Set.range (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) ∧ HasLP f) ∧
    (TopologicalSpace.IsHereditarilyBaireSpace X ↔ ∀ f : X → ℝ, HasLP f → HasPCP f) := by
  refine ⟨fun hX ↦ ?_, (proposition_2_11 X).2 hopen_Fσ⟩
  obtain ⟨U, f, hUo, hUne, hfrag, hnocont, hrange, hlp⟩ := lemma_2_9 hX
  exact ⟨U, f, hUo, hUne, hfrag, hnocont, hrange, hlp hopen_Fσ⟩

/-- Non-degenerate witness for Section 2.3: `ℚ` is a non-Baire perfectly normal space admitting
a fragmentable map with `(LP)` nowhere continuous on a nonempty open set, and
`Metric.DiscreteZeroOne ℝ` is a nonseparable metric space whose identity map has `(Borel 1)`
without `(LP)`. -/
theorem counterexamples_nondegenerate_witness :
    (∃ (U : Set ℚ) (f : ℚ → ℝ),
      IsOpen U ∧ U.Nonempty ∧ IsFragmentable f ∧ (∀ x ∈ U, ¬ ContinuousAt f x) ∧
      Set.range f ⊆ Set.range (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) ∧ HasLP f) ∧
    (Descriptive.IsBaireOne (id : Metric.DiscreteZeroOne ℝ → Metric.DiscreteZeroOne ℝ) ∧
      ¬ HasLP (id : Metric.DiscreteZeroOne ℝ → Metric.DiscreteZeroOne ℝ)) := by
  have hnot_sep : ¬ SeparableSpace (Metric.DiscreteZeroOne ℝ) := by
    intro hsep
    obtain ⟨s, hs_cnt, hs_dense⟩ := hsep.exists_countable_dense
    have hs_univ : s = Set.univ := by
      ext y
      simp only [mem_univ, iff_true]
      obtain ⟨x, hxball, hxs⟩ := Metric.dense_iff.mp hs_dense y (1 / 2) (by norm_num)
      have hxy : x = y := by
        by_contra hne
        have hlt : dist x y < 1 / 2 := Metric.mem_ball.mp hxball
        rw [Metric.DiscreteZeroOne.dist_eq_one_of_ne hne] at hlt
        linarith
      exact hxy ▸ hxs
    rw [hs_univ] at hs_cnt
    exact Set.not_countable_univ hs_cnt
  exact ⟨lemma_2_9_perfectlyNormal not_baireSpace_rat, remark_2_9_nonseparable_id hnot_sep⟩

end BaireCharacterizations

end Papers.arxiv_2512_15912
