module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyu Jia, Yury Polyanskiy, Alexander
   Rakhlin, "A Gapped Scale-Sensitive Dimension and Lower Bounds for Offset Rademacher
   Complexity", arXiv:2509.20618 (v1), https://arxiv.org/abs/2509.20618. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_20618.Defs
public import Papers.arxiv_2509_20618.SequentialDefs
public import PaperLib.Probability.EmpiricalProcess.Shattering

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sequential Tree Covering Bounds for Finite-Alphabet and Real-Valued Classes

Formalization of Sections 3.1–3.2 and Appendix B.1 of `arXiv:2509.20618v1`:

- **Finite-alphabet and finite-class sequential shattering bounds**
  (`two_pow_le_card_pow_of_seqGappedShatters`, `two_pow_le_ncard_of_seqGappedShatters`,
  `seqGappedDim_lt_top_of_finite`).
- **Lemma 3 (`lem: shattering-finite`)**: finite-alphabet tree covering recursion, exact binomial
  bounds (`seqCoveringNumber_le_sum_choose_sub_one`, `seqCoveringNumber_le_sum_choose`), and
  logarithmic tree covering bounds (`log_seqCoveringNumber_le`,
  `log_seqCoveringNumber_le_mul_log_enM`) with explicit finiteness (`≠ ⊤`).
- **Proposition 5 (`prop: seq-covering-fat`)**: discretization reduction from `(c, M, β)`-nets of
  `[-1, 1]` (`log_seqRealCoveringNumber_le_of_net`) and Euclidean `ℓ_∞` tree covering bounds
  (`lt_two_of_seqRealGappedDim_eq_nat`, `log_seqRealCoveringNumber_le`,
  `log_seqRealCoveringNumber_le_of_beta_le_two`).

## Main declarations

- `Papers.arxiv_2509_20618.two_pow_le_card_pow_of_seqGappedShatters`
- `Papers.arxiv_2509_20618.two_pow_le_ncard_of_seqGappedShatters`
- `Papers.arxiv_2509_20618.seqGappedDim_lt_top_of_finite`
- `Papers.arxiv_2509_20618.seqCoveringNumber_le_sum_choose_sub_one`
- `Papers.arxiv_2509_20618.seqCoveringNumber_le_sum_choose`
- `Papers.arxiv_2509_20618.log_seqCoveringNumber_le`
- `Papers.arxiv_2509_20618.log_seqCoveringNumber_le_mul_log_enM`
- `Papers.arxiv_2509_20618.lt_two_of_seqRealGappedDim_eq_nat`
- `Papers.arxiv_2509_20618.log_seqRealCoveringNumber_le_of_net`
- `Papers.arxiv_2509_20618.log_seqRealCoveringNumber_le`
- `Papers.arxiv_2509_20618.log_seqRealCoveringNumber_le_of_beta_le_two`

## Source correspondence

Sections 3.1–3.2 and Appendix B.1 of `arXiv:2509.20618v1`
(`natarajan.tex`):
- `\label{lem: shattering-finite}` (`natarajan.tex:297-300`, proof Appendix B.1 `L708-761`):
  `seqCoveringNumber_le_sum_choose_sub_one`, `seqCoveringNumber_le_sum_choose`,
  `log_seqCoveringNumber_le`, and `log_seqCoveringNumber_le_mul_log_enM`.
- `\label{prop: seq-covering-fat}` (`natarajan.tex:326-331`, proof Appendix B.1 `L767-789`):
  `log_seqRealCoveringNumber_le_of_net`, `lt_two_of_seqRealGappedDim_eq_nat`,
  `log_seqRealCoveringNumber_le_of_beta_le_two`, and `log_seqRealCoveringNumber_le`.

## Formalization Notes

- **Appendix B.1 and Section 3.2 typos (`README.md#formalization-notes` item 6)**:
  `natarajan.tex:330` writes
  `x_{1:n}` for `\bx`; `L721, L723` swap `(d, n)` in `\mathfrak{G}(d, n)` and `g_M(d, n)`;
  `L743` writes `k + 1` for `d + 1`; `L777` writes `t ∈ [n]` for `t ∈ [d]`; and `L783, L787`
  write `{-1, 1}^d` and `depth-d` for `n`. These index typos are corrected in the proofs.
- **Large-scale `β > 2` regime (`natarajan.tex:329`)**: when `β > 2`, the Euclidean net size
  `⌊2 / β⌋` in `L329` vanishes (`0`); `log_seqRealCoveringNumber_le` handles `β > 2` directly via
  `lt_two_of_seqRealGappedDim_eq_nat` (yielding `d = 0`) and a single zero-valued covering tree.
-/

public section
noncomputable section

namespace Papers.arxiv_2509_20618

open Finset Filter ProbabilityTheory Real Set

/-! ### Internal Helpers -/

section Helpers

private lemma enat_toNat_log_le_of_le_nat {x : ℕ∞} {k : ℕ} (hk : 1 ≤ k) (hx : x ≤ k) :
    Real.log (x.toNat : ℝ) ≤ Real.log k := by
  have hne : x ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top k) hx
  rcases Nat.eq_zero_or_pos x.toNat with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact Real.log_nonneg (by exact_mod_cast hk)
  · exact Real.log_le_log (by exact_mod_cast hpos)
      (by exact_mod_cast Nat.cast_le.mp ((ENat.natCast_toNat hne).trans_le hx))

private lemma exists_finset_of_sInf_eq_nat {α : Type*} (Q : Finset α → Prop) {N : ℕ}
    (hN : sInf { k : ℕ∞ | ∃ V : Finset α, k = V.card ∧ Q V } = N) :
    ∃ V : Finset α, V.card = N ∧ Q V := by
  classical
  have hex : ∃ k : ℕ, ∃ V : Finset α, V.card = k ∧ Q V := by
    by_contra! hnone
    have hempty : { k : ℕ∞ | ∃ V : Finset α, k = V.card ∧ Q V } = ∅ := by
      ext k; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
      intro V _ hQV; exact hnone V.card V rfl hQV
    rw [hempty] at hN; simp at hN
  let m := Nat.find hex; obtain ⟨V, hVm, hQV⟩ := Nat.find_spec hex
  have hle1 : (N : ℕ∞) ≤ m := hN ▸ sInf_le ⟨V, congrArg Nat.cast hVm.symm, hQV⟩
  have hle2 : (m : ℕ∞) ≤ N := hN ▸ le_sInf fun k ⟨W, hk, hQW⟩ ↦
    hk ▸ Nat.cast_le.mpr (Nat.find_min' hex ⟨W, rfl, hQW⟩)
  exact ⟨V, hVm.trans (le_antisymm (Nat.cast_le.mp hle2) (Nat.cast_le.mp hle1)), hQV⟩

private lemma exists_finset_of_sInf_le_nat {α : Type*} (Q : Finset α → Prop) {B : ℕ}
    (hB : sInf { k : ℕ∞ | ∃ V : Finset α, k = V.card ∧ Q V } ≤ B) :
    ∃ V : Finset α, V.card ≤ B ∧ Q V := by
  have hne : sInf { k : ℕ∞ | ∃ V : Finset α, k = V.card ∧ Q V } ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top B) hB
  obtain ⟨V, hcard, hQV⟩ := exists_finset_of_sInf_eq_nat Q (ENat.natCast_toNat hne).symm
  exact ⟨V, hcard.trans_le (Nat.cast_le.mp ((ENat.natCast_toNat hne).trans_le hB)), hQV⟩

private lemma exists_first_diff_queryAt {X Y Z : Type*} {d : ℕ}
    (T₁ : MistakeTree X d) (T₂ : MistakeTree Y d) (T₃ : MistakeTree Z d)
    {b₁ b₂ : Fin d → Bool} (hne : b₁ ≠ b₂) :
    ∃ r : Fin d, b₁ r ≠ b₂ r ∧ T₁.queryAt b₁ r = T₁.queryAt b₂ r ∧
      T₂.queryAt b₁ r = T₂.queryAt b₂ r ∧ T₃.queryAt b₁ r = T₃.queryAt b₂ r := by
  have hex : ∃ i : Fin d, b₁ i ≠ b₂ i := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  let S : Finset (Fin d) := Finset.univ.filter fun i ↦ b₁ i ≠ b₂ i
  have hSne : S.Nonempty :=
    let ⟨i, hi⟩ := hex; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let r : Fin d := S.min' hSne
  have hpre : ∀ j : Fin d, j.1 < r.1 → b₁ j = b₂ j := fun j hj ↦ by
    by_contra hjb
    exact absurd (S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjb⟩)) (not_le_of_gt hj)
  exact ⟨r, (Finset.mem_filter.mp (S.min'_mem hSne)).2, queryAt_eq_of_eq_lt T₁ hpre,
    queryAt_eq_of_eq_lt T₂ hpre, queryAt_eq_of_eq_lt T₃ hpre⟩

end Helpers

/-! ### 1. Finite-Alphabet and Finite-Class Sequential Shattering Bounds -/

section FiniteShattering

variable {X Y : Type*} [PseudoMetricSpace Y]

/-- Finite-alphabet exponential inequality `2^d ≤ |Y|^d` whenever `Y` is finite, `α > 0`, and `F`
sequentially `α`-gapped shatters a depth-`d` tree `x`. -/
theorem two_pow_le_card_pow_of_seqGappedShatters [Fintype Y] {F : Set (X → Y)} {α : ℝ}
    (hα : 0 < α) {d : ℕ} {x : MistakeTree X d} (h : SeqGappedShatters F α x) :
    2 ^ d ≤ (Fintype.card Y) ^ d := by
  rcases Nat.lt_or_ge (Fintype.card Y) 2 with hlt | hge
  · have : Subsingleton Y := Fintype.card_le_one_iff_subsingleton.mp (Nat.lt_succ_iff.mp hlt)
    cases d with
    | zero => simp
    | succ k =>
      obtain ⟨s, hsα, _⟩ := seqGappedShatters_iff.mp h
      have hdist :
          dist (s.queryAt (fun _ ↦ false) 0).2 (s.queryAt (fun _ ↦ false) 0).1 = 0 := by
        rw [Subsingleton.elim (s.queryAt (fun _ ↦ false) 0).2 (s.queryAt (fun _ ↦ false) 0).1,
          dist_self]
      linarith [hsα (fun _ ↦ false) 0]
  · exact Nat.pow_le_pow_left hge d

/-- Finite-class exponential cardinality bound: if `F` is finite, `α > 0`, and `F` sequentially
`α`-gapped shatters a tree of depth `d`, then `2^d ≤ F.ncard`. -/
theorem two_pow_le_ncard_of_seqGappedShatters {F : Set (X → Y)} (hF : F.Finite) {α : ℝ}
    (hα : 0 < α) {d : ℕ} {x : MistakeTree X d} (h : SeqGappedShatters F α x) :
    2 ^ d ≤ F.ncard := by
  classical
  obtain ⟨s, hsα, hreal⟩ := seqGappedShatters_iff.mp h
  have : Fintype F := hF.fintype
  let φ : (Fin d → Bool) → F := fun b ↦ ⟨(hreal b).choose, (hreal b).choose_spec.1⟩
  have hinj : Function.Injective φ := by
    intro b₁ b₂ hEq
    by_contra hne
    obtain ⟨i₀, hi₀, hqx, hqs, _⟩ := exists_first_diff_queryAt x s s hne
    have h1 := (hreal b₁).choose_spec.2 i₀
    have h2 := (hreal b₂).choose_spec.2 i₀
    have hfEq : (hreal b₁).choose (x.queryAt b₁ i₀) = (hreal b₂).choose (x.queryAt b₁ i₀) :=
      congrFun (Subtype.ext_iff.mp hEq) (x.queryAt b₁ i₀)
    rw [hqx, hqs] at h1
    have hsame : (s.queryAt b₂ i₀).2 = (s.queryAt b₂ i₀).1 := by
      cases hb1 : b₁ i₀ <;> cases hb2 : b₂ i₀ <;> simp_all
    have hdist : dist (s.queryAt b₂ i₀).2 (s.queryAt b₂ i₀).1 = 0 := by rw [hsame, dist_self]
    linarith [hsα b₂ i₀]
  have hncard : Fintype.card F = F.ncard := by
    rw [Set.ncard_def, ← Set.coe_fintypeCard F, ENat.toNat_natCast]
  simpa [hncard] using Fintype.card_le_of_injective φ hinj

/-- Every finite function class `F` has finite sequential gapped dimension at positive scales. -/
theorem seqGappedDim_lt_top_of_finite {F : Set (X → Y)} (hF : F.Finite) {α : ℝ}
    (hα : 0 < α) : seqGappedDim F α < ⊤ := by
  rw [seqGappedDim_def]
  have hle : sSup { n : ℕ∞ | ∃ d : ℕ, n = d ∧ HasSeqGappedDimGe F α d } ≤ (F.ncard : ℕ∞) :=
    sSup_le fun _ ⟨d, hd_eq, hd⟩ ↦ by
      obtain ⟨x, hx⟩ := hasSeqGappedDimGe_iff.mp hd
      exact hd_eq ▸ Nat.cast_le.mpr ((Nat.lt_pow_self (by norm_num : 1 < 2)).le.trans
        (two_pow_le_ncard_of_seqGappedShatters hF hα hx))
  exact lt_of_le_of_lt hle (ENat.natCast_lt_top _)

end FiniteShattering

/-! ### 2. Lemma 3: Finite-Alphabet Sequential Tree Covering Bounds -/

section FiniteCovering

variable {X Y : Type*} [PseudoMetricSpace Y]

/-- Every nonempty class `F` requires at least one covering tree on any query tree `x`. -/
theorem one_le_seqCoveringNumber_of_nonempty {F : Set (X → Y)} (hF : F.Nonempty) {n : ℕ}
    (x : MistakeTree X n) (α : ℝ) : 1 ≤ seqCoveringNumber F x α := by
  obtain ⟨f₀, hf₀⟩ := hF
  rw [seqCoveringNumber_def]
  refine le_sInf fun k ⟨V, hk, hV⟩ ↦ ?_
  obtain ⟨v, hv, _⟩ := isSeqCover_iff.mp hV f₀ hf₀ (fun _ ↦ false)
  exact hk ▸ Nat.cast_le.mpr (Finset.card_pos.mpr ⟨v, hv⟩)

private lemma seqCoveringNumber_zero_le_one (F : Set (X → Y)) (x : MistakeTree X 0) (α : ℝ) :
    seqCoveringNumber F x α ≤ 1 := by
  have hcov : IsSeqCover F x α {.leaf} := isSeqCover_iff.mpr fun _ _ _ ↦
    ⟨.leaf, Finset.mem_singleton_self _, fun t ↦ t.elim0⟩
  simpa using seqCoveringNumber_le_card hcov

private def constLevelTrees (Y : Type*) [Fintype Y] : ∀ n : ℕ, Finset (MistakeTree Y n)
  | 0 => {.leaf}
  | n + 1 =>
    let _ := Classical.decEq (MistakeTree Y (n + 1))
    (Finset.univ ×ˢ constLevelTrees Y n).image fun p ↦ MistakeTree.node p.1 p.2 p.2

private lemma card_constLevelTrees_le (Y : Type*) [Fintype Y] (n : ℕ) :
    (constLevelTrees Y n).card ≤ (Fintype.card Y) ^ n := by
  induction n with
  | zero => simp [constLevelTrees]
  | succ k ih =>
    let _ := Classical.decEq (MistakeTree Y (k + 1))
    rw [constLevelTrees]
    exact Finset.card_image_le.trans
      (by rw [Finset.card_product, Finset.card_univ, pow_succ']; exact Nat.mul_le_mul_left _ ih)

private lemma exists_mem_constLevelTrees_eq {Y : Type*} [Fintype Y] {n : ℕ} (g : Fin n → Y) :
    ∃ v ∈ constLevelTrees Y n, ∀ b : Fin n → Bool, ∀ t : Fin n, v.queryAt b t = g t := by
  induction n with
  | zero => exact ⟨.leaf, Finset.mem_singleton_self _, fun _ t ↦ t.elim0⟩
  | succ k ih =>
    let _ := Classical.decEq (MistakeTree Y (k + 1))
    obtain ⟨v', hv', hv'_eq⟩ := ih (fun j ↦ g j.succ)
    refine ⟨MistakeTree.node (g 0) v' v', Finset.mem_image.mpr
      ⟨(g 0, v'), Finset.mem_product.mpr ⟨Finset.mem_univ _, hv'⟩, rfl⟩,
      fun b t ↦ Fin.cases (by simp) (fun j ↦ ?_) t⟩
    rw [MistakeTree.queryAt_node_succ]
    cases b 0 <;> simp [hv'_eq]

/-- Finite-alphabet ceiling `N_∞^seq(F, x, α) ≤ |Y|^n` when `0 ≤ α`. -/
theorem seqCoveringNumber_le_card_pow [Fintype Y] (F : Set (X → Y)) {n : ℕ}
    (x : MistakeTree X n) {α : ℝ} (hα : 0 ≤ α) :
    seqCoveringNumber F x α ≤ ((Fintype.card Y) ^ n : ℕ∞) := by
  have hcov : IsSeqCover F x α (constLevelTrees Y n) := isSeqCover_iff.mpr fun f _ b ↦
    let ⟨v, hv, hveq⟩ := exists_mem_constLevelTrees_eq (fun t ↦ f (x.queryAt b t))
    ⟨v, hv, fun t ↦ by simpa [hveq b t] using hα⟩
  exact (seqCoveringNumber_le_card hcov).trans (Nat.cast_le.mpr (card_constLevelTrees_le Y n))

/-- Every class into a finite pseudometric space has `seqCoveringNumber F x α ≠ ⊤` for `0 ≤ α`. -/
theorem seqCoveringNumber_ne_top [Finite Y] (F : Set (X → Y)) {n : ℕ} (x : MistakeTree X n)
    {α : ℝ} (hα : 0 ≤ α) : seqCoveringNumber F x α ≠ ⊤ := by
  have : Fintype Y := Fintype.ofFinite Y
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) (seqCoveringNumber_le_card_pow F x hα)

private lemma exists_isSeqCover_of_eq_nat {F : Set (X → Y)} {n : ℕ} {x : MistakeTree X n}
    {α : ℝ} {N : ℕ} (hN : seqCoveringNumber F x α = (N : ℕ∞)) :
    ∃ V : Finset (MistakeTree Y n), V.card = N ∧ IsSeqCover F x α V := by
  rw [seqCoveringNumber_def] at hN
  exact exists_finset_of_sInf_eq_nat (IsSeqCover F x α) hN

private lemma exists_isSeqCover_of_le_nat {F : Set (X → Y)} {n : ℕ} {x : MistakeTree X n}
    {α : ℝ} {B : ℕ} (hB : seqCoveringNumber F x α ≤ (B : ℕ∞)) :
    ∃ V : Finset (MistakeTree Y n), V.card ≤ B ∧ IsSeqCover F x α V := by
  rw [seqCoveringNumber_def] at hB
  exact exists_finset_of_sInf_le_nat (IsSeqCover F x α) hB

private def gappedBinomSum (M n d : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (d + 1), n.choose i * (M - 1) ^ i

private lemma gappedBinomSum_eq_pow_of_le {M n d : ℕ} (hM : 1 ≤ M) (hnd : n ≤ d) :
    gappedBinomSum M n d = M ^ n := by
  have hsum : gappedBinomSum M n d = ∑ i ∈ Finset.range (n + 1), n.choose i * (M - 1) ^ i := by
    rw [gappedBinomSum, ← Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hnd 1))]
    intro i _ hni
    simp [Nat.choose_eq_zero_of_lt (by simpa [Finset.mem_range] using hni)]
  rw [hsum]
  conv_rhs => rw [← Nat.sub_add_cancel hM, add_pow]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [Nat.cast_id]; ring

private lemma gappedBinomSum_succ_succ (M n d : ℕ) :
    gappedBinomSum M (n + 1) (d + 1) =
      gappedBinomSum M n (d + 1) + (M - 1) * gappedBinomSum M n d := by
  have hL : gappedBinomSum M (n + 1) (d + 1) =
      1 + ∑ i ∈ Finset.range (d + 1), (n + 1).choose (i + 1) * (M - 1) ^ (i + 1) := by
    rw [gappedBinomSum, Finset.sum_range_succ']; simp [add_comm]
  have hR : gappedBinomSum M n (d + 1) =
      1 + ∑ i ∈ Finset.range (d + 1), n.choose (i + 1) * (M - 1) ^ (i + 1) := by
    rw [gappedBinomSum, Finset.sum_range_succ']; simp [add_comm]
  have hsplit : (∑ i ∈ Finset.range (d + 1), (n + 1).choose (i + 1) * (M - 1) ^ (i + 1)) =
        (∑ i ∈ Finset.range (d + 1), n.choose (i + 1) * (M - 1) ^ (i + 1)) +
          (M - 1) * gappedBinomSum M n d := by
    rw [gappedBinomSum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Nat.choose_succ_succ, pow_succ']; ring
  rw [hL, hR, hsplit, add_assoc]

private def padTree {Y : Type*} {n' : ℕ} (V : Finset (MistakeTree Y n'))
    (v₀ : MistakeTree Y n') (i : ℕ) : MistakeTree Y n' :=
  if hi : i < V.card then (V.equivFin.symm ⟨i, hi⟩).1 else v₀

private lemma seqCoveringNumber_node_le_of_forall_dist_le {G : Set (X → Y)} {n' : ℕ}
    (x₀ : X) (xL xR : MistakeTree X n') {α : ℝ} (y₀ : Y)
    (hy₀ : ∀ f ∈ G, dist (f x₀) y₀ ≤ α) {m : ℕ}
    (hL : seqCoveringNumber G xL α ≤ m) (hR : seqCoveringNumber G xR α ≤ m) :
    seqCoveringNumber G (MistakeTree.node x₀ xL xR) α ≤ m := by
  classical
  rcases eq_empty_or_nonempty G with rfl | ⟨f₀, hf₀⟩
  · simp
  obtain ⟨VL, hVL_card, hVL⟩ := exists_isSeqCover_of_le_nat hL
  obtain ⟨VR, hVR_card, hVR⟩ := exists_isSeqCover_of_le_nat hR
  obtain ⟨vL₀, _, _⟩ := isSeqCover_iff.mp hVL f₀ hf₀ (fun _ ↦ false)
  obtain ⟨vR₀, _, _⟩ := isSeqCover_iff.mp hVR f₀ hf₀ (fun _ ↦ false)
  let V : Finset (MistakeTree Y (n' + 1)) := (Finset.range (max VL.card VR.card)).image
    fun i ↦ MistakeTree.node y₀ (padTree VL vL₀ i) (padTree VR vR₀ i)
  have hV_cov : IsSeqCover G (MistakeTree.node x₀ xL xR) α V := isSeqCover_iff.mpr fun f hf b ↦ by
    cases hb0 : b 0
    · obtain ⟨vL, hvL, hcovL⟩ := isSeqCover_iff.mp hVL f hf (fun j ↦ b j.succ)
      obtain ⟨j, hj⟩ := VL.equivFin.symm.surjective ⟨vL, hvL⟩
      refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.mpr
        (lt_of_lt_of_le j.isLt (le_max_left _ _))), Fin.cases (by simpa using hy₀ f hf)
        (fun r ↦ by
          rw [MistakeTree.queryAt_node_succ, MistakeTree.queryAt_node_succ]
          simp only [hb0, Bool.false_eq_true, ↓reduceIte, padTree, j.isLt, ↓reduceDIte, hj]
          exact hcovL r)⟩
    · obtain ⟨vR, hvR, hcovR⟩ := isSeqCover_iff.mp hVR f hf (fun j ↦ b j.succ)
      obtain ⟨j, hj⟩ := VR.equivFin.symm.surjective ⟨vR, hvR⟩
      refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.mpr
        (lt_of_lt_of_le j.isLt (le_max_right _ _))), Fin.cases (by simpa using hy₀ f hf)
        (fun r ↦ by
          rw [MistakeTree.queryAt_node_succ, MistakeTree.queryAt_node_succ]
          simp only [hb0, ↓reduceIte, padTree, j.isLt, ↓reduceDIte, hj]
          exact hcovR r)⟩
  exact (seqCoveringNumber_le_card hV_cov).trans
    (Nat.cast_le.mpr (Finset.card_image_le.trans (by simp [max_le hVL_card hVR_card])))

private lemma seqCoveringNumber_biUnion_le {ι : Type*} (S : Finset ι)
    (G : ι → Set (X → Y)) {n : ℕ} (x : MistakeTree X n) {α : ℝ} {B : ℕ}
    (hG : ∀ k ∈ S, seqCoveringNumber (G k) x α ≤ B) :
    seqCoveringNumber (⋃ k ∈ S, G k) x α ≤ S.card * B := by
  classical
  have hex : ∀ k : ι, ∃ V : Finset (MistakeTree Y n),
      (k ∈ S → V.card ≤ B ∧ IsSeqCover (G k) x α V) := fun k ↦ by
    by_cases hk : k ∈ S
    · obtain ⟨V, hcard, hcov⟩ := exists_isSeqCover_of_le_nat (hG k hk)
      exact ⟨V, fun _ ↦ ⟨hcard, hcov⟩⟩
    · exact ⟨∅, fun h ↦ False.elim (hk h)⟩
  choose V hV using hex
  have hcov_all : IsSeqCover (⋃ k ∈ S, G k) x α (S.biUnion V) :=
    isSeqCover_iff.mpr fun f hf b ↦ by
      simp only [Set.mem_iUnion, exists_prop] at hf
      obtain ⟨k, hk, hfk⟩ := hf
      obtain ⟨v, hv, hdist⟩ := isSeqCover_iff.mp (hV k hk).2 f hfk b
      exact ⟨v, Finset.mem_biUnion.mpr ⟨k, hk, hv⟩, hdist⟩
  exact (seqCoveringNumber_le_card hcov_all).trans (Nat.cast_le.mpr
    (Finset.card_biUnion_le.trans
      ((Finset.sum_le_sum fun k hk ↦ (hV k hk).1).trans_eq (by simp))))

private lemma seqCoveringNumber_union_le {F₁ F₂ : Set (X → Y)} {n : ℕ} (x : MistakeTree X n)
    {α : ℝ} {B₁ B₂ : ℕ} (h1 : seqCoveringNumber F₁ x α ≤ B₁)
    (h2 : seqCoveringNumber F₂ x α ≤ B₂) : seqCoveringNumber (F₁ ∪ F₂) x α ≤ B₁ + B₂ := by
  classical
  obtain ⟨V₁, hV₁_card, hV₁⟩ := exists_isSeqCover_of_le_nat h1
  obtain ⟨V₂, hV₂_card, hV₂⟩ := exists_isSeqCover_of_le_nat h2
  have hcov : IsSeqCover (F₁ ∪ F₂) x α (V₁ ∪ V₂) := isSeqCover_iff.mpr fun f hf b ↦ hf.elim
    (fun hf₁ ↦
      let ⟨v, hv, hdist⟩ := isSeqCover_iff.mp hV₁ f hf₁ b
      ⟨v, Finset.mem_union_left _ hv, hdist⟩)
    (fun hf₂ ↦
      let ⟨v, hv, hdist⟩ := isSeqCover_iff.mp hV₂ f hf₂ b
      ⟨v, Finset.mem_union_right _ hv, hdist⟩)
  exact (seqCoveringNumber_le_card hcov).trans
    (Nat.cast_le.mpr ((Finset.card_union_le V₁ V₂).trans (Nat.add_le_add hV₁_card hV₂_card)))

/-- Sharp binomial-sum sequential tree covering bound: for finite `Y` with `1 ≤ |Y|`, `0 ≤ α`,
and `seqGappedDim F α ≤ d`, every depth-`n` tree `x` satisfies
`N_∞^seq(F, x, α) ≤ ∑_{i=0}^d C(n, i) (|Y| - 1)^i`. -/
theorem seqCoveringNumber_le_sum_choose_sub_one [Fintype Y] (hM : 1 ≤ Fintype.card Y)
    (F : Set (X → Y)) {α : ℝ} (hα : 0 ≤ α) {d : ℕ} (hd : seqGappedDim F α ≤ d)
    {n : ℕ} (x : MistakeTree X n) :
    seqCoveringNumber F x α ≤
      ((∑ i ∈ Finset.range (d + 1), n.choose i * (Fintype.card Y - 1) ^ i : ℕ) : ℕ∞) := by
  classical
  set M := Fintype.card Y
  change seqCoveringNumber F x α ≤ (gappedBinomSum M n d : ℕ∞)
  suffices h : ∀ s : ℕ, ∀ (F : Set (X → Y)) (n d : ℕ) (x : MistakeTree X n),
      n + d = s → seqGappedDim F α ≤ d → seqCoveringNumber F x α ≤ gappedBinomSum M n d from
    h (n + d) F n d x rfl hd
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro F n d x hsum hd
    rcases eq_empty_or_nonempty F with rfl | ⟨f₀, hf₀⟩
    · simp
    by_cases hnd : n ≤ d
    · rw [gappedBinomSum_eq_pow_of_le hM hnd]
      exact seqCoveringNumber_le_card_pow F x hα
    have hdn : d < n := not_le.mp hnd
    rcases Nat.eq_zero_or_pos d with rfl | hdpos
    · simp only [gappedBinomSum, zero_add, Finset.range_one, Finset.sum_singleton,
        Nat.choose_zero_right, pow_zero, mul_one, Nat.cast_one]
      have hdist_le : ∀ z : X, ∀ f ∈ F, dist (f z) (f₀ z) ≤ α := fun z f hf ↦ by
        by_contra! hlt
        exact (seqGappedDim_le_nat_iff.mp hd) (hasSeqGappedDimGe_iff.mpr ⟨.node z .leaf .leaf,
          seqGappedShatters_node.mpr ⟨(f₀ z, f z), hlt.le,
            seqGappedShatters_leaf.mpr ⟨f₀, Set.mem_sep_iff.mpr ⟨hf₀, rfl⟩⟩,
            seqGappedShatters_leaf.mpr ⟨f, Set.mem_sep_iff.mpr ⟨hf, rfl⟩⟩⟩⟩)
      have hcov : IsSeqCover F x α {mapMistakeTree f₀ x} := isSeqCover_iff.mpr fun f hf b ↦
        ⟨mapMistakeTree f₀ x, Finset.mem_singleton_self _,
          fun t ↦ by simpa using hdist_le (x.queryAt b t) f hf⟩
      simpa using seqCoveringNumber_le_card hcov
    obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hdpos.ne'
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    cases x with
    | node x₀ xL xR =>
      let Fk : Y → Set (X → Y) := fun k ↦ {f ∈ F | f x₀ = k}
      let K : Finset Y := Finset.univ.filter fun k : Y ↦ HasSeqGappedDimGe (Fk k) α (d' + 1)
      have hK_dist : ∀ a ∈ K, ∀ b ∈ K, dist b a < α := fun a ha b hb ↦ by
        by_contra! hge
        exact (seqGappedDim_le_nat_iff.mp hd) (hasSeqGappedDimGe_succ_iff.mpr
          ⟨x₀, (a, b), hge, (Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩)
      have hFk_notK : ∀ k ∈ Finset.univ \ K,
          seqCoveringNumber (Fk k) (.node x₀ xL xR) α ≤ gappedBinomSum M n' d' := fun k hk ↦ by
        have hdim_k : seqGappedDim (Fk k) α ≤ d' := seqGappedDim_le_nat_iff.mpr
          (by simpa [K] using (Finset.mem_sdiff.mp hk).2)
        exact seqCoveringNumber_node_le_of_forall_dist_le x₀ xL xR k
          (fun f hf ↦ by obtain ⟨_, rfl⟩ := Set.mem_sep_iff.mp hf; simpa using hα)
          (ih (n' + d') (by omega) (Fk k) n' d' xL rfl hdim_k)
          (ih (n' + d') (by omega) (Fk k) n' d' xR rfl hdim_k)
      rw [gappedBinomSum_succ_succ]
      by_cases hK_empty : K = ∅
      · have hF_eq : F = ⋃ k ∈ (Finset.univ \ K), Fk k := by
          ext f
          simp only [Set.mem_iUnion, exists_prop, Finset.mem_sdiff, Finset.mem_univ,
            hK_empty, Finset.notMem_empty, not_false_eq_true, and_true, true_and, Fk,
            Set.mem_sep_iff]
          exact ⟨fun hf ↦ ⟨f x₀, hf, rfl⟩, fun ⟨_, hf, _⟩ ↦ hf⟩
        have hmul_le : (Finset.univ \ K).card * gappedBinomSum M n' d' ≤
            gappedBinomSum M n' (d' + 1) + (M - 1) * gappedBinomSum M n' d' := by
          have h1 : M * gappedBinomSum M n' d' =
              1 * gappedBinomSum M n' d' + (M - 1) * gappedBinomSum M n' d' := by
            rw [← Nat.add_mul, Nat.add_sub_of_le hM]
          rw [show (Finset.univ \ K).card = M by simp [hK_empty, M], h1, one_mul]
          exact Nat.add_le_add_right
            (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_succ (d' + 1)))) _
        exact (hF_eq ▸ seqCoveringNumber_biUnion_le (Finset.univ \ K) Fk
          (.node x₀ xL xR) hFk_notK).trans (Nat.cast_le.mpr hmul_le)
      · obtain ⟨k₀, hk₀⟩ := Finset.nonempty_iff_ne_empty.mpr hK_empty
        let F' : Set (X → Y) := {f ∈ F | f x₀ ∈ K}
        have hF'_dim : seqGappedDim F' α ≤ d' + 1 :=
          (seqGappedDim_mono_set (fun _ h ↦ (Set.mem_sep_iff.mp h).1) α).trans hd
        have hF'_cov : seqCoveringNumber F' (.node x₀ xL xR) α ≤ gappedBinomSum M n' (d' + 1) :=
          seqCoveringNumber_node_le_of_forall_dist_le x₀ xL xR k₀
            (fun f hf ↦ (hK_dist k₀ hk₀ (f x₀) (Set.mem_sep_iff.mp hf).2).le)
            (ih (n' + (d' + 1)) (by omega) F' n' (d' + 1) xL rfl hF'_dim)
            (ih (n' + (d' + 1)) (by omega) F' n' (d' + 1) xR rfl hF'_dim)
        have hF_eq : F = F' ∪ ⋃ k ∈ (Finset.univ \ K), Fk k := by
          ext f
          simp only [Set.mem_union, Set.mem_iUnion, exists_prop, Finset.mem_sdiff,
            Finset.mem_univ, true_and, F', Fk, Set.mem_sep_iff]
          exact ⟨fun hf ↦ if hfx : f x₀ ∈ K then Or.inl ⟨hf, hfx⟩
            else Or.inr ⟨f x₀, hfx, hf, rfl⟩,
            fun h ↦ h.elim (fun hx ↦ hx.1) (fun ⟨_, _, hf, _⟩ ↦ hf)⟩
        have hcard_diff : (Finset.univ \ K).card ≤ M - 1 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ K), Finset.card_univ]
          exact Nat.sub_le_sub_left (Finset.card_pos.mpr ⟨k₀, hk₀⟩) M
        exact (hF_eq ▸ seqCoveringNumber_union_le (.node x₀ xL xR) hF'_cov
          (seqCoveringNumber_biUnion_le (Finset.univ \ K) Fk (.node x₀ xL xR) hFk_notK)).trans
          (Nat.cast_le.mpr (Nat.add_le_add_left (Nat.mul_le_mul_right _ hcard_diff) _))

/-- Binomial-sum sequential tree covering bound: for any finite `Y` (including possibly empty
`Y`), `0 ≤ α`, and `seqGappedDim F α ≤ d`, every depth-`n` tree `x` satisfies
`N_∞^seq(F, x, α) ≤ ∑_{i=0}^d C(n, i) |Y|^i`. -/
theorem seqCoveringNumber_le_sum_choose [Fintype Y] (F : Set (X → Y)) {α : ℝ} (hα : 0 ≤ α)
    {d : ℕ} (hd : seqGappedDim F α ≤ d) {n : ℕ} (x : MistakeTree X n) :
    seqCoveringNumber F x α ≤
      ((∑ i ∈ Finset.range (d + 1), n.choose i * Fintype.card Y ^ i : ℕ) : ℕ∞) := by
  rcases Nat.eq_zero_or_pos (Fintype.card Y) with hM0 | hMpos
  · have : IsEmpty Y := Fintype.card_eq_zero_iff.mp hM0
    rcases eq_empty_or_nonempty F with rfl | ⟨f₀, _⟩
    · simp
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · refine (seqCoveringNumber_zero_le_one F x α).trans (Nat.cast_le.mpr ?_)
        simpa using Finset.single_le_sum (f := fun i ↦ (0 : ℕ).choose i * Fintype.card Y ^ i)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.succ_pos d))
      · exact False.elim (IsEmpty.false (f₀ (x.queryAt (fun _ ↦ false) ⟨0, hn⟩)))
  · refine (seqCoveringNumber_le_sum_choose_sub_one hMpos F hα hd x).trans (Nat.cast_le.mpr ?_)
    exact Finset.sum_le_sum fun i _ ↦
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le _ 1) i)

/-- Refined logarithmic sequential tree covering bound for `1 ≤ d ≤ n`: for finite `Y` with
`1 ≤ |Y|`, `0 ≤ α`, `seqGappedDim F α ≤ d`, and `1 ≤ d ≤ n`, `seqCoveringNumber F x α ≠ ⊤` and
`log N_∞^seq(F, x, α) ≤ d log(e n |Y| / d)`. -/
theorem log_seqCoveringNumber_le [Fintype Y] (hM : 1 ≤ Fintype.card Y) (F : Set (X → Y))
    {α : ℝ} (hα : 0 ≤ α) {d : ℕ} (hd : seqGappedDim F α ≤ d) (hd1 : 1 ≤ d) {n : ℕ}
    (hdn : d ≤ n) (x : MistakeTree X n) :
    seqCoveringNumber F x α ≠ ⊤ ∧
      Real.log ((seqCoveringNumber F x α).toNat : ℝ) ≤
        (d : ℝ) * Real.log (Real.exp 1 * n * Fintype.card Y / d) := by
  set M := Fintype.card Y
  have hcov_sum := seqCoveringNumber_le_sum_choose_sub_one hM F hα hd x
  set B : ℕ := ∑ i ∈ Finset.range (d + 1), n.choose i * (M - 1) ^ i
  have hne : seqCoveringNumber F x α ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top B) hcov_sum
  have hB_pos : 1 ≤ B := by
    simpa [B] using Finset.single_le_sum (f := fun i ↦ n.choose i * (M - 1) ^ i)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.succ_pos d))
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hsum_le : (B : ℝ) ≤ (M : ℝ) ^ d * ∑ i ∈ Finset.range (d + 1), (n.choose i : ℝ) := by
    dsimp [B]; push_cast [Nat.cast_sub hM]; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [mul_comm ((M : ℝ) ^ d)]
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (by linarith) (by linarith) i).trans
        (pow_le_pow_right₀ hM1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))))
      (Nat.cast_nonneg _)
  have hB_real : (B : ℝ) ≤ (Real.exp 1 * n * M / d) ^ d := by
    calc (B : ℝ) ≤ (M : ℝ) ^ d * (Real.exp 1 * n / d) ^ d :=
          hsum_le.trans (mul_le_mul_of_nonneg_left
            (ProbabilityTheory.sum_choose_le_exp_mul_div_pow hd1 hdn) (by positivity))
      _ = (Real.exp 1 * n * M / d) ^ d := by rw [← mul_pow]; ring_nf
  exact ⟨hne, (enat_toNat_log_le_of_le_nat hB_pos hcov_sum).trans
    (by simpa [Real.log_pow] using Real.log_le_log (by exact_mod_cast hB_pos) hB_real)⟩

/-- Logarithmic sequential tree covering bound: for finite `Y` with `1 ≤ |Y|`, `0 ≤ α`,
`seqGappedDim F α ≤ d`, and `1 ≤ n`, every depth-`n` tree `x` satisfies
`seqCoveringNumber F x α ≠ ⊤` and `log N_∞^seq(F, x, α) ≤ d log(e n |Y|)`. -/
theorem log_seqCoveringNumber_le_mul_log_enM [Fintype Y] (hM : 1 ≤ Fintype.card Y)
    (F : Set (X → Y)) {α : ℝ} (hα : 0 ≤ α) {d : ℕ} (hd : seqGappedDim F α ≤ d)
    {n : ℕ} (hn : 1 ≤ n) (x : MistakeTree X n) :
    seqCoveringNumber F x α ≠ ⊤ ∧
      Real.log ((seqCoveringNumber F x α).toNat : ℝ) ≤
        (d : ℝ) * Real.log (Real.exp 1 * n * Fintype.card Y) := by
  set M := Fintype.card Y
  have hcov_sum := seqCoveringNumber_le_sum_choose_sub_one hM F hα hd x
  refine ⟨ne_top_of_le_ne_top (ENat.natCast_ne_top _) hcov_sum, ?_⟩
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1en : (1 : ℝ) ≤ Real.exp 1 * n :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp zero_le_one) hn1
  rcases Nat.eq_zero_or_pos d with rfl | hdpos
  · simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right,
      pow_zero, mul_one, Nat.cast_one] at hcov_sum
    simpa using enat_toNat_log_le_of_le_nat le_rfl hcov_sum
  · by_cases hdn : d ≤ n
    · have href := (log_seqCoveringNumber_le hM F hα hd hdpos hdn x).2
      have hdiv : Real.exp 1 * n * M / (d : ℝ) ≤ Real.exp 1 * n * M :=
        div_le_self (by positivity) (by exact_mod_cast hdpos)
      exact href.trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hdiv)
        (Nat.cast_nonneg d))
    · have hnd : n ≤ d := le_of_not_ge hdn
      have hpow := seqCoveringNumber_le_card_pow F x hα
      have h1M : 1 ≤ M ^ n := Nat.one_le_pow n M hM
      have hM_le : ((M ^ n : ℕ) : ℝ) ≤ (Real.exp 1 * n * M) ^ d := by
        rw [Nat.cast_pow]
        exact (pow_le_pow_right₀ hM1 hnd).trans
          (pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_left (by positivity) h1en) d)
      exact (enat_toNat_log_le_of_le_nat h1M hpow).trans
        (by simpa [Real.log_pow] using Real.log_le_log (by exact_mod_cast h1M) hM_le)

end FiniteCovering

/-! ### 3. Proposition 5: Real-Valued Sequential Gapped Covering Bounds -/

section RealCovering

variable {X : Type*}

/-- Every nonempty real-valued class requires at least one covering tree on any query tree `x`. -/
theorem one_le_seqRealCoveringNumber_of_nonempty {c : ℝ → ℝ → ℝ} {F : Set (X → ℝ)}
    (hF : F.Nonempty) {n : ℕ} (x : MistakeTree X n) (α : ℝ) :
    1 ≤ seqRealCoveringNumber c F x α := by
  obtain ⟨f₀, hf₀⟩ := hF; rw [seqRealCoveringNumber_def]
  refine le_sInf fun k ⟨V, hk, hV⟩ ↦ ?_
  obtain ⟨v, hv, _⟩ := isSeqRealCover_iff.mp hV f₀ hf₀ (fun _ ↦ false)
  exact hk ▸ Nat.cast_le.mpr (Finset.card_pos.mpr ⟨v, hv⟩)

/-- General `(c, M, β)`-net sequential tree covering bound: if `c` is a pseudometric on `[-1, 1]`
and `u : Fin M → ℝ` (`1 ≤ M`) is a `β`-net of `[-1, 1]`, then for every `F ⊆ [-1, 1]^X` with
`seqRealGappedDim c F α β ≤ d`, `0 < α`, and `1 ≤ n`,
`seqRealCoveringNumber c F x (α + β) ≠ ⊤` and
`log N_{c, ∞}^seq(F, x, α + β) ≤ d log(e n M)`. -/
theorem log_seqRealCoveringNumber_le_of_net {c : ℝ → ℝ → ℝ}
    (hc_self : ∀ y ∈ Set.Icc (-1 : ℝ) 1, c y y = 0)
    (hc_symm : ∀ y z, y ∈ Set.Icc (-1 : ℝ) 1 → z ∈ Set.Icc (-1 : ℝ) 1 → c y z = c z y)
    (hc_tri : ∀ y z w, y ∈ Set.Icc (-1 : ℝ) 1 → z ∈ Set.Icc (-1 : ℝ) 1 →
      w ∈ Set.Icc (-1 : ℝ) 1 → c y w ≤ c y z + c z w)
    (F : Set (X → ℝ)) (hF : ∀ f ∈ F, ∀ z, f z ∈ Set.Icc (-1 : ℝ) 1)
    {α β : ℝ} (hα : 0 < α)
    {M : ℕ} (hM : 1 ≤ M) (u : Fin M → ℝ) (hu_mem : ∀ i, u i ∈ Set.Icc (-1 : ℝ) 1)
    (hu_net : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∃ i, c y (u i) ≤ β)
    {d : ℕ} (hd : seqRealGappedDim c F α β ≤ d) {n : ℕ} (hn : 1 ≤ n)
    (x : MistakeTree X n) :
    seqRealCoveringNumber c F x (α + β) ≠ ⊤ ∧
      Real.log ((seqRealCoveringNumber c F x (α + β)).toNat : ℝ) ≤
        (d : ℝ) * Real.log (Real.exp 1 * n * M) := by
  classical
  let pm : PseudoMetricSpace (Fin M) :=
    { dist := fun a b ↦ c (u a) (u b)
      dist_self := fun a ↦ hc_self (u a) (hu_mem a)
      dist_comm := fun a b ↦ hc_symm (u a) (u b) (hu_mem a) (hu_mem b)
      dist_triangle := fun a b w ↦
        hc_tri (u a) (u b) (u w) (hu_mem a) (hu_mem b) (hu_mem w)
      edist_dist := fun _ _ ↦ rfl }
  have hcard_pos : 1 ≤ Fintype.card (Fin M) := by simpa using hM
  let barF : Set (X → Fin M) := { g : X → Fin M | ∃ f ∈ F, ∀ z, c (f z) (u (g z)) ≤ β }
  have hshat : ∀ k : ℕ,
      HasSeqGappedDimGe (Y := Fin M) barF α k → HasSeqRealGappedDimGe c F α β k := by
    intro k hk
    obtain ⟨x', hx'⟩ := hasSeqGappedDimGe_iff.mp hk
    obtain ⟨s_bar, hs_bar, hreal⟩ := seqGappedShatters_iff.mp hx'
    refine hasSeqRealGappedDimGe_iff.mpr ⟨x', seqRealGappedShatters_iff.mpr
      ⟨mapMistakeTree (fun p : Fin M × Fin M ↦ (u p.1, u p.2)) s_bar,
        fun b t ↦ by simp [hu_mem],
        fun b t ↦ by rw [queryAt_mapMistakeTree]; exact hs_bar b t, fun b ↦ ?_⟩⟩
    obtain ⟨g, ⟨f, hf, hfg⟩, hEq⟩ := hreal b
    exact ⟨f, hf, fun t ↦ by simpa [hEq t, apply_ite u] using hfg (x'.queryAt b t)⟩
  have hdim_le : seqGappedDim (Y := Fin M) barF α ≤ d := by
    rw [seqGappedDim_def]
    refine (sSup_le fun _ hm ↦ ?_).trans hd
    obtain ⟨k, hk_eq, hk⟩ := mem_ofPred_eq.mp hm
    exact hk_eq ▸ (hshat k hk).le_seqRealGappedDim
  obtain ⟨hne_bar, hcov_bound⟩ :=
    log_seqCoveringNumber_le_mul_log_enM hcard_pos barF hα.le hdim_le hn x
  rw [Fintype.card_fin] at hcov_bound
  set N := (seqCoveringNumber (Y := Fin M) barF x α).toNat
  obtain ⟨V_bar, hV_bar_card, hV_bar⟩ :=
    exists_isSeqCover_of_eq_nat (ENat.natCast_toNat hne_bar).symm
  let liftTree : MistakeTree (Fin M) n → MistakeTree ℝ n := mapMistakeTree u
  have hV_cov : IsSeqRealCover c F x (α + β) (V_bar.image liftTree) :=
    isSeqRealCover_iff.mpr fun f hf b ↦ by
      let g : X → Fin M := fun z ↦ (hu_net (f z) (hF f hf z)).choose
      obtain ⟨v_bar, hv_bar, hdist_bar⟩ :=
        isSeqCover_iff.mp hV_bar g ⟨f, hf, fun z ↦ (hu_net (f z) (hF f hf z)).choose_spec⟩ b
      refine ⟨liftTree v_bar, Finset.mem_image_of_mem liftTree hv_bar, fun t ↦ ?_⟩
      have htri := hc_tri (f (x.queryAt b t)) (u (g (x.queryAt b t)))
        (u (v_bar.queryAt b t)) (hF f hf (x.queryAt b t)) (hu_mem _) (hu_mem _)
      have h1 : c (f (x.queryAt b t)) (u (g (x.queryAt b t))) ≤ β :=
        (hu_net (f (x.queryAt b t)) (hF f hf (x.queryAt b t))).choose_spec
      simpa [liftTree, add_comm] using htri.trans (add_le_add h1 (hdist_bar t))
  have hreal_le_N : seqRealCoveringNumber c F x (α + β) ≤ N :=
    (seqRealCoveringNumber_le_card hV_cov).trans
      (Nat.cast_le.mpr (Finset.card_image_le.trans_eq hV_bar_card))
  refine ⟨ne_top_of_le_ne_top (ENat.natCast_ne_top N) hreal_le_N, ?_⟩
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · have hzero : seqRealCoveringNumber c F x (α + β) = 0 :=
      le_antisymm (hreal_le_N.trans_eq (by rw [hN0, Nat.cast_zero])) bot_le
    simpa [hzero, hN0] using hcov_bound
  · exact (enat_toNat_log_le_of_le_nat hNpos hreal_le_N).trans hcov_bound

private lemma exists_seq_euclid_net {β : ℝ} (hβ0 : 0 < β) (hβ2 : β ≤ 2) :
    ∃ M : ℕ, 1 ≤ M ∧ ∃ u : Fin M → ℝ, (∀ i, u i ∈ Set.Icc (-1 : ℝ) 1) ∧
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∃ i, |y - u i| ≤ β) ∧ (M : ℝ) ≤ 2 / β := by
  let M : ℕ := Nat.floor (2 / β)
  have hM : 1 ≤ M := Nat.le_floor (by exact_mod_cast (one_le_div hβ0).mpr hβ2)
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have h1M_le : 1 / (M : ℝ) ≤ β := by
    have hlt : 2 / β < 2 * M := (Nat.lt_floor_add_one (2 / β)).trans_le
      (by exact_mod_cast (by omega : M + 1 ≤ 2 * M))
    rw [div_lt_iff₀ hβ0] at hlt; rw [div_le_iff₀ hMpos]; nlinarith
  let u : Fin M → ℝ := fun i ↦ -1 + (2 * (i.val : ℝ) + 1) / (M : ℝ)
  refine ⟨M, hM, u, fun i ↦ ?_, fun y hy ↦ ?_, Nat.floor_le (by positivity)⟩
  · have hiM : (i.val : ℝ) + 1 ≤ M := by exact_mod_cast i.isLt
    have hdiv_le : (2 * (i.val : ℝ) + 1) / (M : ℝ) ≤ 2 := by rw [div_le_iff₀ hMpos]; linarith
    exact ⟨by linarith [show 0 ≤ (2 * (i.val : ℝ) + 1) / (M : ℝ) by positivity], by linarith⟩
  · let z : ℝ := (y + 1) * M / 2
    have hz0 : 0 ≤ z := div_nonneg (mul_nonneg (by linarith [hy.1]) hMpos.le) zero_le_two
    have hzM : z ≤ M := by dsimp [z]; nlinarith [hy.2]
    let k : ℕ := min (Nat.floor z) (M - 1)
    have hkM : k < M := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hM zero_lt_one)
    refine ⟨⟨k, hkM⟩, ?_⟩
    have hzk : |z - ((k : ℝ) + 1 / 2)| ≤ 1 / 2 := by
      by_cases hfl : Nat.floor z ≤ M - 1
      · have hk_eq : k = Nat.floor z := min_eq_left hfl
        have h1 : (k : ℝ) ≤ z := hk_eq ▸ Nat.floor_le hz0
        have h2 : z < (k : ℝ) + 1 := hk_eq ▸ Nat.lt_floor_add_one z
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · have hMz : (M : ℝ) ≤ z := (by exact_mod_cast (by omega : M ≤ Nat.floor z) :
          (M : ℝ) ≤ Nat.floor z).trans (Nat.floor_le hz0)
        have hkR : (k : ℝ) = M - 1 := by
          dsimp [k]; rw [min_eq_right (by omega), Nat.cast_sub hM, Nat.cast_one]
        rw [le_antisymm hzM hMz, hkR, show (M : ℝ) - ((M : ℝ) - 1 + 1 / 2) = 1 / 2 by ring]
        norm_num
    have hdiff : y - u ⟨k, hkM⟩ = (2 / (M : ℝ)) * (z - ((k : ℝ) + 1 / 2)) := by
      dsimp [u, z]; field_simp [hMpos.ne']; ring
    rw [hdiff, abs_mul, abs_of_pos (by positivity)]
    exact (mul_le_mul_of_nonneg_left hzk (by positivity)).trans
      (by linarith [show (2 / (M : ℝ)) * (1 / 2) = 1 / (M : ℝ) by ring])

/-- If `F ⊆ [-1, 1]^X` has finite positive Euclidean sequential gapped dimension
`seqRealGappedDim (fun a b ↦ |a - b|) F α β = d` with `1 ≤ d`, then `β < 2` (since for `2 ≤ β` any
nonempty `F` with `α ≤ 2` shatters trees of arbitrary depth via `(-1, 1)`). -/
theorem lt_two_of_seqRealGappedDim_eq_nat {F : Set (X → ℝ)}
    (hF : ∀ f ∈ F, ∀ z, f z ∈ Set.Icc (-1 : ℝ) 1) {α β : ℝ} {d : ℕ} (hd_pos : 1 ≤ d)
    (hd : seqRealGappedDim (fun a b ↦ |a - b|) F α β = d) : β < 2 := by
  by_contra! hβ2
  obtain ⟨x₁, s₁, hs₁I, hs₁α, hL₁, _⟩ := hasSeqRealGappedDimGe_succ_iff.mp
    ((natCast_le_seqRealGappedDim_iff le_rfl).mp (hd ▸ Nat.cast_le.mpr hd_pos))
  obtain ⟨f₀, hf₀⟩ := hL₁.nonempty
  have hf₀F : f₀ ∈ F := (Set.mem_sep_iff.mp hf₀).1
  have hα2 : α ≤ 2 := by
    rcases le_abs'.mp hs₁α with h | h <;> linarith [hs₁I.1.1, hs₁I.1.2, hs₁I.2.1, hs₁I.2.2]
  have hall : ∀ k : ℕ, HasSeqRealGappedDimGe (fun a b ↦ |a - b|) F α β k := fun k ↦ by
    induction k with
    | zero => exact hasSeqRealGappedDimGe_zero_iff.mpr ⟨f₀, hf₀F⟩
    | succ k ihk =>
      exact hasSeqRealGappedDimGe_succ_iff.mpr ⟨x₁, (-1, 1),
        ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩,
        by norm_num; exact hα2,
        ihk.mono_set (fun f hf ↦ Set.mem_sep_iff.mpr ⟨hf, abs_le.mpr
          ⟨by linarith [(hF f hf x₁).1], by linarith [(hF f hf x₁).2]⟩⟩),
        ihk.mono_set (fun f hf ↦ Set.mem_sep_iff.mpr ⟨hf, abs_le.mpr
          ⟨by linarith [(hF f hf x₁).1], by linarith [(hF f hf x₁).2]⟩⟩)⟩
  exact (seqRealGappedDim_le_nat_iff.mp hd.le) (hall (d + 1))

/-- Euclidean sequential tree covering bound for `F ⊆ [-1, 1]^X`, `0 < α`, `β ∈ (0, 2]`,
`1 ≤ n`, and `seqRealGappedDim (fun a b ↦ |a - b|) F α β ≤ d`:
`seqRealCoveringNumber (fun a b ↦ |a - b|) F x (α + β) ≠ ⊤` and
`log N_∞^seq(F, x, α + β) ≤ d log(2 e n / β)`. -/
theorem log_seqRealCoveringNumber_le_of_beta_le_two (F : Set (X → ℝ))
    (hF : ∀ f ∈ F, ∀ z, f z ∈ Set.Icc (-1 : ℝ) 1)
    {α β : ℝ} (hα : 0 < α) (hβ : β ∈ Set.Ioc (0 : ℝ) 2)
    {d : ℕ} (hd : seqRealGappedDim (fun a b ↦ |a - b|) F α β ≤ d)
    {n : ℕ} (hn : 1 ≤ n) (x : MistakeTree X n) :
    seqRealCoveringNumber (fun a b ↦ |a - b|) F x (α + β) ≠ ⊤ ∧
      Real.log ((seqRealCoveringNumber (fun a b ↦ |a - b|) F x (α + β)).toNat : ℝ) ≤
        (d : ℝ) * Real.log (2 * Real.exp 1 * n / β) := by
  obtain ⟨hβ0, hβ2⟩ := hβ
  obtain ⟨M, hM, u, hu_mem, hu_net, hM_le⟩ := exists_seq_euclid_net hβ0 hβ2
  obtain ⟨hne, hlog⟩ := log_seqRealCoveringNumber_le_of_net (c := fun a b ↦ |a - b|)
    (fun y _ ↦ by rw [sub_self, abs_zero]) (fun y z _ _ ↦ abs_sub_comm y z)
    (fun y z w _ _ _ ↦ abs_sub_le y z w) F hF hα hM u hu_mem hu_net hd hn x
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  exact ⟨hne, hlog.trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
    ((mul_le_mul_of_nonneg_left hM_le (by positivity)).trans_eq (by ring)))
    (Nat.cast_nonneg d))⟩

/-- Euclidean sequential tree covering bound: for every `F ⊆ [-1, 1]^X`, `0 < α`, `0 < β`,
`1 ≤ n`, and `seqRealGappedDim (fun a b ↦ |a - b|) F α β = d`, every depth-`n` tree `x`
satisfies `seqRealCoveringNumber (fun a b ↦ |a - b|) F x (α + β) ≠ ⊤` and
`log N_∞^seq(F, x, α + β) ≤ d log(2 e n / β)` (with no `β ≤ 2` restriction). -/
theorem log_seqRealCoveringNumber_le (F : Set (X → ℝ))
    (hF : ∀ f ∈ F, ∀ z, f z ∈ Set.Icc (-1 : ℝ) 1)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {d : ℕ} (hd : seqRealGappedDim (fun a b ↦ |a - b|) F α β = d)
    {n : ℕ} (hn : 1 ≤ n) (x : MistakeTree X n) :
    seqRealCoveringNumber (fun a b ↦ |a - b|) F x (α + β) ≠ ⊤ ∧
      Real.log ((seqRealCoveringNumber (fun a b ↦ |a - b|) F x (α + β)).toNat : ℝ) ≤
        (d : ℝ) * Real.log (2 * Real.exp 1 * n / β) := by
  by_cases hβ2 : β ≤ 2
  · exact log_seqRealCoveringNumber_le_of_beta_le_two F hF hα ⟨hβ, hβ2⟩ hd.le hn x
  · have h2β : 2 < β := lt_of_not_ge hβ2
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · have hcov : IsSeqRealCover (fun a b ↦ |a - b|) F x (α + β)
          {mapMistakeTree (fun _ ↦ (0 : ℝ)) x} := isSeqRealCover_iff.mpr fun f hf b ↦
        ⟨mapMistakeTree (fun _ ↦ (0 : ℝ)) x, Finset.mem_singleton_self _, fun t ↦ by
          have hfI := hF f hf (x.queryAt b t)
          simp only [queryAt_mapMistakeTree, sub_zero]
          exact (abs_le.mpr ⟨hfI.1, hfI.2⟩).trans (by linarith)⟩
      have hle1 : seqRealCoveringNumber (fun a b ↦ |a - b|) F x (α + β) ≤ 1 := by
        simpa using seqRealCoveringNumber_le_card hcov
      exact ⟨ne_top_of_le_ne_top (ENat.natCast_ne_top 1) hle1,
        by simpa using enat_toNat_log_le_of_le_nat le_rfl hle1⟩
    · exact False.elim ((lt_irrefl (2 : ℝ))
        (h2β.trans (lt_two_of_seqRealGappedDim_eq_nat hF hd_pos hd)))

end RealCovering

end Papers.arxiv_2509_20618
