module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Iyer, "Lifting for Arbitrary
   Gadgets", arXiv:2503.24351, https://arxiv.org/abs/2503.24351. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Computability.QueryComplexity.Measures
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Communication.Protocol
public import CslibFrontier.Computability.Communication.Rank
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Computability.QueryComplexity.Degree
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2503_24351.Defs
import CslibFrontier.Computability.Communication.DistinctRows
import CslibFrontier.Computability.DecisionTree.Sensitivity
import CslibFrontier.Computability.QueryComplexity.Huang
import CslibFrontier.Computability.QueryComplexity.Midrijanis
import CslibFrontier.Computability.QueryComplexity.Threshold
import CslibFrontier.Foundations.BooleanAnalysis.Degree
import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import CslibFrontier.Foundations.Data.BitString.Sign
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2503_24351.MainTheorem
import Papers.arxiv_2503_24351.MatrixHelpers

/-!
# Yang's Rank Lifting, Corollary `cor`, and Rank-Independent Lifting (`arXiv:2503.24351`, §1 & §5)

This module formalizes Section 5 (Proof of Corollary 1 via Lemma `lemma:rank-lb`) and the
rank-independent lifting consequences of Section 1 of Siddharth Iyer, *Lifting for Arbitrary
Gadgets* (`arXiv:2503.24351`):
- `yang_rank_lifting_of_pos`, `yang_rank_lifting` (`lemma:rank-lb`):
  `rk_ℝ(f ∘ g) ≥ (rk_ℝ(g) - 1) ^ deg(f)`.
- `yang_degree_cc_lifting`: `D(f ∘ g) ≥ deg(f) · log₂(rk_ℝ(g) - 1)`.
- `cor_sensitivity_degree_lifting` (`cor`):
  `D(f ∘ g) ≥ (s(f) · deg(f)) / (2 s(f) + deg(f)) · c · (D(g) / log₂ rk(g) + log₂ rk(g))`.
- `rank_independent_lifting` (`eq:rank-ind-lb`):
  `D(f ∘ g) ≥ Ω(min(s(f), deg(f)) · √D(g))`.
- `decisionTree_lifting`: `D(f ∘ g) ≥ Ω(DT(f) ^ (1 / 6) · √D(g))` via Huang's sensitivity theorem
  and Midrijānis's `DT(f) ≤ 2 deg(f)³`.
- `or_lifting`: `D(OR_n ∘ g) ≥ Ω(n · √D(g))` for `OR_n = Cslib.threshold n 1`.
-/

public section

namespace Papers.arxiv_2503_24351

open Cslib Cslib.Communication
open scoped Matrix

/-! ## 1. Dual Basis Construction and Lemma `lemma:rank-lb` (Yang's Rank Lifting) -/

private theorem mem_span_image_finset_iff {R α V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    (I : Finset α) (f : α → V) (v : V) :
    v ∈ Submodule.span R (f '' (I : Set α)) ↔ ∃ u : I → R, v = ∑ x : I, u x • f x.1 := by
  classical
  constructor
  · intro hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨x₀, hx₀, rfl⟩
      refine ⟨fun x ↦ if x.1 = x₀ then 1 else 0, ?_⟩
      symm
      rw [Finset.sum_eq_single (⟨x₀, hx₀⟩ : I)]
      · simp
      · intro x _ hne
        have hvne : x.1 ≠ x₀ := fun h ↦ hne (Subtype.ext h)
        simp [hvne]
      · intro hnot
        exact absurd (Finset.mem_univ (⟨x₀, hx₀⟩ : I)) hnot
    · refine ⟨0, ?_⟩
      simp
    · rintro _ _ _ _ ⟨u₁, rfl⟩ ⟨u₂, rfl⟩
      refine ⟨u₁ + u₂, ?_⟩
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp [add_smul]
    · rintro c _ _ ⟨u, rfl⟩
      refine ⟨c • u, ?_⟩
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp [smul_smul]
  · rintro ⟨u, rfl⟩
    refine Submodule.sum_mem _ fun x _ ↦ ?_
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x.1, x.2, rfl⟩)

/-- From any real matrix `M : Matrix X Y ℝ` with `1 ≤ M.rank`, extract `M.rank - 1` rows that
remain linearly independent together with the all-ones vector `fun _ ↦ 1`. -/
private theorem exists_indep_rows_with_ones {X Y : Type*} [Finite X] [Fintype Y]
    (M : Matrix X Y ℝ) (hrk : 1 ≤ M.rank) [Nonempty Y] :
    ∃ xBas : Fin (M.rank - 1) → X,
      LinearIndependent ℝ (Fin.cons (fun _ : Y ↦ (1 : ℝ))
        (fun a : Fin (M.rank - 1) ↦ fun y : Y ↦ M (xBas a) y)) := by
  classical
  let := Fintype.ofFinite X
  let oneVec : Y → ℝ := fun _ ↦ 1
  obtain ⟨I, hIcard, hIlin, _⟩ := exists_row_basis_univ_eq ℝ M
  have hIne : I.Nonempty := Finset.card_pos.mp (by omega)
  by_cases hone : oneVec ∈ Submodule.span ℝ (Set.image (fun x : X ↦ fun y : Y ↦ M x y) (I : Set X))
  · obtain ⟨u, hu⟩ := (mem_span_image_finset_iff I (fun x y ↦ M x y) oneVec).mp hone
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : I, u x₀ ≠ 0 := by
      by_contra h0
      push Not at h0
      have hzero : oneVec = 0 := by
        rw [hu]
        exact Finset.sum_eq_zero fun x _ ↦ by rw [h0 x, zero_smul]
      have h10 := congrFun hzero (Classical.arbitrary Y)
      simp [oneVec] at h10
    let I' : Finset X := I.erase x₀.1
    have hI'card : I'.card = M.rank - 1 := by
      rw [Finset.card_erase_of_mem x₀.2, hIcard]
    let eI' : Fin (M.rank - 1) ≃ I' := (finCongr hI'card.symm).trans I'.equivFin.symm
    let xBas : Fin (M.rank - 1) → X := fun a ↦ (eI' a).1
    refine ⟨xBas, ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_succ] at hc
    simp only [Fin.cons_zero, Fin.cons_succ] at hc
    let eI : Fin (M.rank - 1) → I := fun a ↦ ⟨xBas a, Finset.erase_subset _ _ (eI' a).2⟩
    have heI_inj : Function.Injective eI := by
      intro a₁ a₂ h
      exact eI'.injective (Subtype.ext (congrArg (Subtype.val : I → X) h))
    have heI_ne : ∀ a : Fin (M.rank - 1), eI a ≠ x₀ := by
      intro a heq
      have hmem : (eI' a).1 ∈ I' := (eI' a).2
      have hx0_eq : (eI' a).1 = x₀.1 := congrArg Subtype.val heq
      rw [hx0_eq] at hmem
      exact (Finset.notMem_erase x₀.1 I) hmem
    let coeffI : I → ℝ := fun x ↦
      c 0 * u x + ∑ a : Fin (M.rank - 1), if eI a = x then c a.succ else 0
    have hc_sum : ∑ x : I, coeffI x • (fun y : Y ↦ M x.1 y) = 0 := by
      have hc0 : (c 0 • ∑ x : I, u x • (fun y : Y ↦ M x.1 y)) +
          ∑ a : Fin (M.rank - 1), c a.succ • (fun y : Y ↦ M (xBas a) y) = 0 := by
        rw [← hu]
        exact hc
      rw [Finset.smul_sum] at hc0
      have hsub_sum : (∑ a : Fin (M.rank - 1), c a.succ • (fun y : Y ↦ M (xBas a) y)) =
          ∑ x : I, (∑ a : Fin (M.rank - 1), if eI a = x then c a.succ else 0) •
            (fun y : Y ↦ M x.1 y) := by
        have h1 : (∑ a : Fin (M.rank - 1), c a.succ • (fun y : Y ↦ M (xBas a) y)) =
            ∑ a : Fin (M.rank - 1), ∑ x : I,
              (if eI a = x then c a.succ • (fun y : Y ↦ M x.1 y) else 0) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          symm
          rw [Finset.sum_eq_single (eI a)]
          · simp [eI]
          · intro x _ hne; simp [hne.symm]
          · intro hnot; exact absurd (Finset.mem_univ (eI a)) hnot
        have h2 : (∑ a : Fin (M.rank - 1), ∑ x : I,
              (if eI a = x then c a.succ • (fun y : Y ↦ M x.1 y) else 0)) =
            ∑ x : I, ∑ a : Fin (M.rank - 1),
              (if eI a = x then c a.succ • (fun y : Y ↦ M x.1 y) else 0) := Finset.sum_comm
        have h3 : (∑ x : I, ∑ a : Fin (M.rank - 1),
              (if eI a = x then c a.succ • (fun y : Y ↦ M x.1 y) else 0)) =
            ∑ x : I, (∑ a : Fin (M.rank - 1), if eI a = x then c a.succ else 0) •
              (fun y : Y ↦ M x.1 y) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_smul]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          split_ifs <;> simp
        exact h1.trans (h2.trans h3)
      rw [hsub_sum, ← Finset.sum_add_distrib] at hc0
      have hcoeff_eq : (∑ x : I, coeffI x • (fun y : Y ↦ M x.1 y)) =
          ∑ x : I, (c 0 • u x • (fun y : Y ↦ M x.1 y) +
            (∑ a : Fin (M.rank - 1), if eI a = x then c a.succ else 0) •
              (fun y : Y ↦ M x.1 y)) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        dsimp [coeffI]
        rw [add_smul, smul_smul]
      rw [hcoeff_eq]
      exact hc0
    have hcoeff_0 := Fintype.linearIndependent_iff.mp hIlin coeffI hc_sum
    have hc0_eq : c 0 = 0 := by
      have h0x := hcoeff_0 x₀
      have hsum0 : (∑ a : Fin (M.rank - 1), if eI a = x₀ then c a.succ else 0) = 0 :=
        Finset.sum_eq_zero fun a _ ↦ by simp [heI_ne a]
      dsimp [coeffI] at h0x
      rw [hsum0, add_zero] at h0x
      exact (mul_eq_zero.mp h0x).resolve_right hx₀
    intro k
    refine Fin.cases hc0_eq (fun a ↦ ?_) k
    have hax := hcoeff_0 (eI a)
    dsimp [coeffI] at hax
    rw [hc0_eq, zero_mul, zero_add] at hax
    rw [Finset.sum_eq_single a] at hax
    · simpa using hax
    · intro a' _ hne
      have hne' : eI a' ≠ eI a := fun h ↦ hne (heI_inj h)
      simp [hne']
    · intro hnot
      exact absurd (Finset.mem_univ a) hnot
  · obtain ⟨x₀, hx₀⟩ := hIne
    let I' : Finset X := I.erase x₀
    have hI'card : I'.card = M.rank - 1 := by
      rw [Finset.card_erase_of_mem hx₀, hIcard]
    let eI' : Fin (M.rank - 1) ≃ I' := (finCongr hI'card.symm).trans I'.equivFin.symm
    let xBas : Fin (M.rank - 1) → X := fun a ↦ (eI' a).1
    refine ⟨xBas, ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_succ] at hc
    simp only [Fin.cons_zero, Fin.cons_succ] at hc
    have hc0_eq : c 0 = 0 := by
      by_contra hc0_ne
      have hcomb : oneVec = (-(c 0)⁻¹) • ∑ a : Fin (M.rank - 1), c a.succ •
          (fun y : Y ↦ M (xBas a) y) := by
        have hsc := congrArg (fun v ↦ (-(c 0)⁻¹) • v) hc
        simp only [smul_add, smul_smul, neg_mul, inv_mul_cancel₀ hc0_ne, neg_one_smul,
          smul_zero] at hsc
        calc
          oneVec = oneVec + (-oneVec + -(c 0)⁻¹ • ∑ a : Fin (M.rank - 1),
              c a.succ • (fun y : Y ↦ M (xBas a) y)) := by
            rw [hsc, add_zero]
          _ = -(c 0)⁻¹ • ∑ a : Fin (M.rank - 1), c a.succ • (fun y : Y ↦ M (xBas a) y) := by
            abel
      apply hone
      rw [hcomb]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ ↦ ?_)
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact ⟨xBas a, Finset.erase_subset _ _ (eI' a).2, rfl⟩
    rw [hc0_eq, zero_smul, zero_add] at hc
    let eI : Fin (M.rank - 1) → I := fun a ↦ ⟨xBas a, Finset.erase_subset _ _ (eI' a).2⟩
    have heI_inj : Function.Injective eI := by
      intro a₁ a₂ h
      exact eI'.injective (Subtype.ext (congrArg (Subtype.val : I → X) h))
    let coeffI : I → ℝ := fun x ↦
      ∑ a : Fin (M.rank - 1), if eI a = x then c a.succ else 0
    have hc_sum : ∑ x : I, coeffI x • (fun y : Y ↦ M x.1 y) = 0 := by
      have h1 : (∑ a : Fin (M.rank - 1), c a.succ • (fun y : Y ↦ M (xBas a) y)) =
          ∑ a : Fin (M.rank - 1), ∑ x : I,
            (if eI a = x then c a.succ • (fun y : Y ↦ M x.1 y) else 0) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        symm
        rw [Finset.sum_eq_single (eI a)]
        · simp [eI]
        · intro x _ hne; simp [hne.symm]
        · intro hnot; exact absurd (Finset.mem_univ (eI a)) hnot
      have h2 : (∑ a : Fin (M.rank - 1), ∑ x : I,
            (if eI a = x then c a.succ • (fun y : Y ↦ M x.1 y) else 0)) =
          ∑ x : I, ∑ a : Fin (M.rank - 1),
            (if eI a = x then c a.succ • (fun y : Y ↦ M x.1 y) else 0) := Finset.sum_comm
      have h3 : (∑ x : I, ∑ a : Fin (M.rank - 1),
            (if eI a = x then c a.succ • (fun y : Y ↦ M x.1 y) else 0)) =
          ∑ x : I, coeffI x • (fun y : Y ↦ M x.1 y) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        dsimp [coeffI]
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        split_ifs <;> simp
      rw [← h3, ← h2, ← h1]
      exact hc
    have hcoeff_0 := Fintype.linearIndependent_iff.mp hIlin coeffI hc_sum
    intro k
    refine Fin.cases hc0_eq (fun a ↦ ?_) k
    have hax := hcoeff_0 (eI a)
    dsimp [coeffI] at hax
    rw [Finset.sum_eq_single a] at hax
    · simpa using hax
    · intro a' _ hne
      have hne' : eI a' ≠ eI a := fun h ↦ hne (heI_inj h)
      simp [hne']
    · intro hnot
      exact absurd (Finset.mem_univ a) hnot

private theorem exists_dual_vectors {Y : Type*} [Fintype Y] {m : ℕ}
    (vec : Fin (m + 1) → (Y → ℝ)) (hlin : LinearIndependent ℝ vec) :
    ∃ v : Fin m → (Y → ℝ),
      (∀ a : Fin m, ∑ y : Y, vec 0 y * v a y = 0) ∧
      ∀ (a' a : Fin m), ∑ y : Y, vec a'.succ y * v a y = if a' = a then 1 else 0 := by
  classical
  let A : Matrix (Fin (m + 1)) Y ℝ := fun k y ↦ vec k y
  have hcol : ∀ k : Fin (m + 1), vec k ∈ LinearMap.range Aᵀ.mulVecLin := by
    intro k
    refine ⟨Pi.single k 1, ?_⟩
    ext y
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rfl
  let vecInRange : Fin (m + 1) → LinearMap.range Aᵀ.mulVecLin := fun k ↦ ⟨vec k, hcol k⟩
  have hlinRange : LinearIndependent ℝ vecInRange := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : ∑ k : Fin (m + 1), c k • vec k = 0 := by
      ext y
      simpa [vecInRange, Submodule.coe_sum, Submodule.coe_smul] using
        congr_fun (congrArg Subtype.val hc) y
    exact Fintype.linearIndependent_iff.mp hlin c h0
  have hle_rank : m + 1 ≤ A.rank := by
    have h1 := hlinRange.fintype_card_le_finrank
    rw [Fintype.card_fin, ← Matrix.rank, Matrix.rank_transpose] at h1
    exact h1
  have hfin_dom : Module.finrank ℝ (Fin (m + 1) → ℝ) ≤ m + 1 := by
    let bas : Finset (Fin (m + 1) → ℝ) := Finset.univ.image fun k : Fin (m + 1) ↦ Pi.single k 1
    have htop : (⊤ : Submodule ℝ (Fin (m + 1) → ℝ)) ≤
        Submodule.span ℝ (bas : Set (Fin (m + 1) → ℝ)) := by
      intro w _
      have hw : w = ∑ k : Fin (m + 1), w k • Pi.single k (1 : ℝ) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hw]
      exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
    calc
      Module.finrank ℝ (Fin (m + 1) → ℝ)
        = Module.finrank ℝ (⊤ : Submodule ℝ (Fin (m + 1) → ℝ)) := by simp
      _ ≤ Module.finrank ℝ (Submodule.span ℝ (bas : Set (Fin (m + 1) → ℝ))) :=
          Submodule.finrank_mono htop
      _ ≤ bas.card := by simpa using finrank_span_le_card (bas : Set (Fin (m + 1) → ℝ))
      _ ≤ (Finset.univ : Finset (Fin (m + 1))).card := Finset.card_image_le
      _ = m + 1 := Fintype.card_fin _
  have hfin_eq : Module.finrank ℝ (LinearMap.range A.mulVecLin) =
      Module.finrank ℝ (Fin (m + 1) → ℝ) := by
    have h1 : Module.finrank ℝ (LinearMap.range A.mulVecLin) ≤
        Module.finrank ℝ (Fin (m + 1) → ℝ) := Submodule.finrank_le _
    rw [Matrix.rank] at hle_rank
    omega
  have hrange_top : LinearMap.range A.mulVecLin = ⊤ :=
    Submodule.eq_top_of_finrank_eq hfin_eq
  choose v hv using fun a : Fin m ↦ show Pi.single a.succ (1 : ℝ) ∈ LinearMap.range A.mulVecLin by
    rw [hrange_top]; trivial
  refine ⟨v, ?_, ?_⟩
  · intro a
    have h0 : (A *ᵥ v a) 0 = (Pi.single a.succ (1 : ℝ) : Fin (m + 1) → ℝ) 0 := congr_fun (hv a) 0
    simp only [A, Matrix.mulVec, dotProduct, Pi.single_apply,
      (Fin.succ_ne_zero a).symm, ↓reduceIte] at h0
    exact h0
  · intro a' a
    have h1 : (A *ᵥ v a) a'.succ = (Pi.single a.succ (1 : ℝ) : Fin (m + 1) → ℝ) a'.succ :=
      congr_fun (hv a) a'.succ
    simp only [A, Matrix.mulVec, dotProduct, Pi.single_apply, Fin.succ_inj] at h1
    simpa [eq_comm] using h1

/-- **Lemma `lemma:rank-lb`** (Yang's rank lifting, `arXiv:2503.24351`, Section 5) for positive
degree: for every `f : BooleanFunction n` with `1 ≤ deg(f)` and every finite gadget `g : X → Y →
Bool`, `(rk_ℝ(g) - 1) ^ deg(f) ≤ rk_ℝ(f ∘ g)`. -/
theorem yang_rank_lifting_of_pos {n : ℕ} (f : BooleanFunction n)
    (hd_pos : 1 ≤ QueryComplexity.degree f) {X Y : Type*} [Finite X] [Fintype Y]
    (g : X → Y → Bool) :
    ((communicationMatrix ℝ g).rank - 1) ^ QueryComplexity.degree f ≤
      (communicationMatrix ℝ (composeGadget f g)).rank := by
  classical
  let := Fintype.ofFinite X
  let d := QueryComplexity.degree f
  let r := (communicationMatrix ℝ g).rank
  have hd_pos' : 0 < d := hd_pos
  by_cases hr1 : r ≤ 1
  · have hr0 : r - 1 = 0 := by omega
    rw [show (communicationMatrix ℝ g).rank - 1 = r - 1 from rfl, hr0, zero_pow hd_pos'.ne']
    exact Nat.zero_le _
  · have hr_pos : 1 ≤ r := by omega
    have hXne : Nonempty X := by
      by_contra hemp
      rw [not_nonempty_iff] at hemp
      have hr0 : r = 0 := by
        dsimp [r]; rw [Matrix.rank]
        have hbot : LinearMap.range (communicationMatrix ℝ g).mulVecLin = ⊥ := by
          rw [Submodule.eq_bot_iff]
          rintro v ⟨_, rfl⟩
          ext x
          exact (hemp.false x).elim
        rw [hbot, finrank_bot]
      omega
    have hYne : Nonempty Y := by
      by_contra hemp
      rw [not_nonempty_iff] at hemp
      have hr0 : r = 0 := by
        dsimp [r]; rw [Matrix.rank]
        have hbot : LinearMap.range (communicationMatrix ℝ g).mulVecLin = ⊥ := by
          rw [Submodule.eq_bot_iff]
          rintro v ⟨w, rfl⟩
          ext x
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
          exact Finset.sum_eq_zero fun y _ ↦ (hemp.false y).elim
        rw [hbot, finrank_bot]
      omega
    let x₀ : X := Classical.arbitrary X
    let y₀ : Y := Classical.arbitrary Y
    let r' := r - 1
    obtain ⟨xBas, hvec_lin⟩ := exists_indep_rows_with_ones (communicationMatrix ℝ g) hr_pos
    let vec : Fin (r' + 1) → (Y → ℝ) := Fin.cons (fun _ : Y ↦ (1 : ℝ))
      (fun a : Fin r' ↦ fun y : Y ↦ communicationMatrix ℝ g (xBas a) y)
    obtain ⟨v, hv0, hvδ⟩ := exists_dual_vectors vec hvec_lin
    have hv_zero : ∀ a : Fin r', ∑ y : Y, v a y = 0 := fun a ↦ by simpa [vec] using hv0 a
    have hv_orth : ∀ a' a : Fin r', ∑ y : Y, communicationMatrix ℝ g (xBas a') y * v a y =
        if a' = a then 1 else 0 := fun a' a ↦ by simpa [vec] using hvδ a' a
    -- Extract a Fourier subset `S` of maximum cardinality `d` with nonzero Fourier coefficient.
    let fSign : BitString n → ℝ := fun z ↦ BitString.signVal (f z)
    have hdeg_sign : BitString.totalDegree fSign = d :=
      (QueryComplexity.degree_eq_totalDegree_signVal f).symm
    obtain ⟨S, hScard_td, hS_coeff⟩ :=
      BitString.exists_card_eq_totalDegree_fourierCoeff_ne_zero (f := fSign) (by omega)
    have hScard : S.card = d := hScard_td.trans hdeg_sign
    have hdeg_vanish : ∀ T : Finset (Fin n), d < T.card → BitString.fourierCoeff fSign T = 0 :=
      (BitString.totalDegree_le_iff_fourierCoeff_eq_zero (f := fSign) (D := d)).mp hdeg_sign.le
    let eS : Fin d ≃ S := (finCongr hScard.symm).trans S.equivFin.symm
    let idxS : Fin d → Fin n := fun k ↦ (eS k).1
    have hidxS_mem : ∀ k : Fin d, idxS k ∈ S := fun k ↦ (eS k).2
    have hidxS_inj : Function.Injective idxS := fun k₁ k₂ h ↦ eS.injective (Subtype.ext h)
    let rowIn : (Fin d → Fin r') → (Fin n → X) := fun α i ↦
      if hi : i ∈ S then xBas (α (eS.symm ⟨i, hi⟩)) else x₀
    let embedY : (Fin d → Y) → (Fin n → Y) := fun ys i ↦
      if hi : i ∈ S then ys (eS.symm ⟨i, hi⟩) else y₀
    let colVec : (Fin d → Fin r') → (Fin n → Y) → ℝ := fun β y ↦
      (∏ k : Fin d, v (β k) (y (idxS k))) * (if ∀ i ∉ S, y i = y₀ then 1 else 0)
    have hrow_idx : ∀ α k, rowIn α (idxS k) = xBas (α k) := by
      intro α k
      have hkS := hidxS_mem k
      have heq : (⟨idxS k, hkS⟩ : S) = eS k := Subtype.ext rfl
      simp [rowIn, dite_eq_left hkS, heq]
    have hembed_idx : ∀ ys k, embedY ys (idxS k) = ys k := by
      intro ys k
      have hkS := hidxS_mem k
      have heq : (⟨idxS k, hkS⟩ : S) = eS k := Subtype.ext rfl
      simp [embedY, dite_eq_left hkS, heq]
    have hrow_out : ∀ α {i : Fin n}, i ∉ S → rowIn α i = x₀ := fun α i hi ↦ by simp [rowIn, hi]
    have hembed_out : ∀ ys {i : Fin n}, i ∉ S → embedY ys i = y₀ := fun ys i hi ↦ by
      simp [embedY, hi]
    let c₀ : ℝ := -(1 / 2 : ℝ) * BitString.fourierCoeff fSign S * (-2 : ℝ) ^ d
    have hc₀_ne : c₀ ≠ 0 := by
      dsimp [c₀]
      exact mul_ne_zero (mul_ne_zero (by norm_num) hS_coeff) (pow_ne_zero _ (by norm_num))
    have hgram : ∀ α β : Fin d → Fin r',
        (∑ y : Fin n → Y, communicationMatrix ℝ (composeGadget f g) (rowIn α) y * colVec β y) =
          if α = β then c₀ else 0 := by
      intro α β
      have hsum_restrict :
          (∑ y : Fin n → Y,
              communicationMatrix ℝ (composeGadget f g) (rowIn α) y * colVec β y) =
            ∑ ys : Fin d → Y,
              communicationMatrix ℝ (composeGadget f g) (rowIn α) (embedY ys) *
                (∏ k : Fin d, v (β k) (ys k)) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun y : Fin n → Y ↦ ∀ i ∉ S, y i = y₀)]
        have hzero_out : ∑ y ∈ Finset.univ.filter (fun y : Fin n → Y ↦ ¬∀ i ∉ S, y i = y₀),
            communicationMatrix ℝ (composeGadget f g) (rowIn α) y * colVec β y = 0 := by
          refine Finset.sum_eq_zero fun y hy ↦ ?_
          have hnot := (Finset.mem_filter.mp hy).2
          simp [colVec, hnot]
        rw [hzero_out, add_zero]
        refine Finset.sum_bij (fun y _ ↦ fun k ↦ y (idxS k)) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro y₁ hy₁ y₂ hy₂ heq
          have h1 := (Finset.mem_filter.mp hy₁).2
          have h2 := (Finset.mem_filter.mp hy₂).2
          funext i
          by_cases hi : i ∈ S
          · let k := eS.symm ⟨i, hi⟩
            have hk_idx : idxS k = i := by simp [idxS, k]
            rw [← hk_idx]
            exact congrFun heq k
          · rw [h1 i hi, h2 i hi]
        · intro ys _
          refine ⟨embedY ys, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ↦
            hembed_out ys hi⟩, ?_⟩
          funext k
          exact hembed_idx ys k
        · intro y hy
          have h1 := (Finset.mem_filter.mp hy).2
          have hem_eq : embedY (fun k ↦ y (idxS k)) = y := by
            funext i
            by_cases hi : i ∈ S
            · let k := eS.symm ⟨i, hi⟩
              have hk_idx : idxS k = i := by simp [idxS, k]
              simp [embedY, dite_eq_left hi, k, hk_idx]
            · simp [embedY, hi, h1 i hi]
          rw [hem_eq]
          dsimp only [colVec]
          split_ifs
          ring
      rw [hsum_restrict]
      have hcomm_bool : ∀ b : Bool, (if b then (1 : ℝ) else 0) =
          (1 / 2 : ℝ) * (1 - BitString.signVal b) := by
        intro b; cases b <;> norm_num
      have hterm_fourier : ∀ ys : Fin d → Y,
          communicationMatrix ℝ (composeGadget f g) (rowIn α) (embedY ys) =
            (1 / 2 : ℝ) - (1 / 2 : ℝ) * ∑ T : Finset (Fin n),
              BitString.fourierCoeff fSign T *
                BitString.chi ℝ T (fun i ↦ g (rowIn α i) (embedY ys i)) := by
        intro ys
        have hcomm_eq : communicationMatrix ℝ (composeGadget f g) (rowIn α) (embedY ys) =
            if (f fun i ↦ g (rowIn α i) (embedY ys i)) = true then 1 else 0 := by
          rw [communicationMatrix_apply, composeGadget_apply]
        rw [hcomm_eq, hcomm_bool]
        have hinv := BitString.sum_fourierCoeff_mul_chi fSign
          (fun i ↦ g (rowIn α i) (embedY ys i))
        change (1 / 2 : ℝ) * (1 - fSign (fun i ↦ g (rowIn α i) (embedY ys i))) = _
        rw [← hinv]
        ring
      simp_rw [hterm_fourier, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
      have hconst0 : (∑ ys : Fin d → Y, (1 / 2 : ℝ) * ∏ k : Fin d, v (β k) (ys k)) = 0 := by
        rw [← Finset.mul_sum, ← Fintype.prod_sum fun k (y : Y) ↦ v (β k) y]
        let k0 : Fin d := ⟨0, hd_pos'⟩
        have hp0 : (∏ k : Fin d, ∑ y : Y, v (β k) y) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ k0) (hv_zero (β k0))
        rw [hp0, mul_zero]
      rw [hconst0, zero_sub, Finset.sum_comm]
      have hT_sum : ∀ T : Finset (Fin n),
          (∑ ys : Fin d → Y, (1 / 2 : ℝ) *
              (BitString.fourierCoeff fSign T *
                BitString.chi ℝ T (fun i ↦ g (rowIn α i) (embedY ys i))) *
              ∏ k : Fin d, v (β k) (ys k)) =
            if T = S then (1 / 2 : ℝ) * BitString.fourierCoeff fSign S * (-2 : ℝ) ^ d *
              (if α = β then 1 else 0) else 0 := by
        intro T
        have hchi : ∀ ys : Fin d → Y,
            BitString.chi ℝ T (fun i ↦ g (rowIn α i) (embedY ys i)) =
              (∏ i ∈ T \ S, BitString.signVal (g x₀ y₀)) *
              ∏ k : Fin d,
                (if idxS k ∈ T then BitString.signVal (g (xBas (α k)) (ys k)) else 1) := by
          intro ys
          rw [BitString.chi_eq_prod_signVal]
          have hsplit : T = (T \ S) ∪ (T ∩ S) := (Finset.sdiff_union_inter T S).symm
          have hdisj : Disjoint (T \ S) (T ∩ S) :=
            Finset.disjoint_left.mpr fun i hi1 hi2 ↦
              (Finset.mem_sdiff.mp hi1).2 (Finset.mem_inter.mp hi2).2
          conv_lhs => rw [hsplit, Finset.prod_union hdisj]
          congr 1
          · refine Finset.prod_congr rfl fun i hi ↦ ?_
            have hiNot : i ∉ S := (Finset.mem_sdiff.mp hi).2
            rw [hrow_out α hiNot, hembed_out ys hiNot]
          · let Kf : Finset (Fin d) := Finset.univ.filter fun k ↦ idxS k ∈ T
            have himg : T ∩ S = Kf.image idxS := by
              ext i
              simp only [Kf, Finset.mem_inter, Finset.mem_image, Finset.mem_filter,
                Finset.mem_univ, true_and]
              constructor
              · rintro ⟨hiT, hiS⟩
                refine ⟨eS.symm ⟨i, hiS⟩, ?_, ?_⟩ <;> simp [idxS, hiT]
              · rintro ⟨k, hkT, rfl⟩
                exact ⟨hkT, hidxS_mem k⟩
            rw [himg, Finset.prod_image (fun k₁ _ k₂ _ h ↦ hidxS_inj h), Finset.prod_filter]
            refine Finset.prod_congr rfl fun k _ ↦ ?_
            split_ifs with hkT
            · rw [hrow_idx α k, hembed_idx ys k]
            · rfl
        have hpull_T : (∑ ys : Fin d → Y, (1 / 2 : ℝ) *
            (BitString.fourierCoeff fSign T *
              BitString.chi ℝ T (fun i ↦ g (rowIn α i) (embedY ys i))) *
            ∏ k : Fin d, v (β k) (ys k)) =
            (1 / 2 : ℝ) * BitString.fourierCoeff fSign T *
              (∏ i ∈ T \ S, BitString.signVal (g x₀ y₀)) *
              ∏ k : Fin d, ∑ y : Y,
                (if idxS k ∈ T then BitString.signVal (g (xBas (α k)) y) else 1) * v (β k) y := by
          have hterm_eq : ∀ ys : Fin d → Y,
              (1 / 2 : ℝ) * (BitString.fourierCoeff fSign T *
                BitString.chi ℝ T (fun i ↦ g (rowIn α i) (embedY ys i))) *
                ∏ k : Fin d, v (β k) (ys k) =
              ((1 / 2 : ℝ) * BitString.fourierCoeff fSign T *
                (∏ i ∈ T \ S, BitString.signVal (g x₀ y₀))) *
                ∏ k : Fin d, ((if idxS k ∈ T then BitString.signVal (g (xBas (α k)) (ys k)) else 1)
                  * v (β k) (ys k)) := by
            intro ys
            rw [hchi ys, Finset.prod_mul_distrib]
            ring
          simp_rw [hterm_eq]
          rw [← Finset.mul_sum]
          congr 1
          exact (Fintype.prod_sum fun k (y : Y) ↦
            (if idxS k ∈ T then BitString.signVal (g (xBas (α k)) y) else 1) * v (β k) y).symm
        rw [hpull_T]
        by_cases hTS : T = S
        · rw [hTS]
          simp only [↓reduceIte, Finset.sdiff_self, Finset.prod_empty, mul_one]
          have hfac : ∀ k : Fin d,
              (∑ y : Y, (if idxS k ∈ S then BitString.signVal (g (xBas (α k)) y) else 1) *
                v (β k) y) = if α k = β k then (-2 : ℝ) else 0 := by
            intro k
            simp only [hidxS_mem k, ↓reduceIte]
            have hsign : ∀ y : Y, BitString.signVal (g (xBas (α k)) y) =
                1 - 2 * communicationMatrix ℝ g (xBas (α k)) y := by
              intro y
              rw [BitString.signVal_eq_one_sub_two_mul_bitVal]
              cases hg : g (xBas (α k)) y <;> simp [hg]
            have hsum_k : (∑ y : Y, BitString.signVal (g (xBas (α k)) y) * v (β k) y) =
                (∑ y : Y, v (β k) y) -
                  2 * ∑ y : Y, communicationMatrix ℝ g (xBas (α k)) y * v (β k) y := by
              calc
                ∑ y : Y, BitString.signVal (g (xBas (α k)) y) * v (β k) y
                  = ∑ y : Y, (v (β k) y -
                      2 * (communicationMatrix ℝ g (xBas (α k)) y * v (β k) y)) := by
                    refine Finset.sum_congr rfl fun y _ ↦ ?_
                    rw [hsign y]; ring
                _ = (∑ y : Y, v (β k) y) -
                      2 * ∑ y : Y, communicationMatrix ℝ g (xBas (α k)) y * v (β k) y := by
                    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
            rw [hsum_k, hv_zero (β k), hv_orth (α k) (β k)]
            split_ifs <;> ring
          simp_rw [hfac]
          by_cases hαβ : α = β
          · rw [hαβ]
            simp only [↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            ring
          · simp only [hαβ, ↓reduceIte, mul_zero]
            have hex : ∃ k : Fin d, α k ≠ β k := by
              by_contra hall
              apply hαβ; funext k; exact of_not_not fun h ↦ hall ⟨k, h⟩
            rcases hex with ⟨k, hk⟩
            have hprod0 : (∏ j : Fin d, if α j = β j then (-2 : ℝ) else 0) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
            rw [hprod0, mul_zero]
        · simp only [hTS, ↓reduceIte]
          by_cases hdeg : d < T.card
          · rw [hdeg_vanish T hdeg]; simp
          · have hle : T.card ≤ S.card := by rw [hScard]; omega
            have hnot_sub : ¬S ⊆ T := fun hsub ↦
              hTS (Finset.eq_of_subset_of_card_le hsub hle).symm
            rw [Finset.not_subset] at hnot_sub
            rcases hnot_sub with ⟨i, hiS, hiT⟩
            let k := eS.symm ⟨i, hiS⟩
            have hk_idx : idxS k = i := by simp [idxS, k]
            have hkT : idxS k ∉ T := hk_idx ▸ hiT
            have hprod0 : (∏ k' : Fin d, ∑ y : Y,
                (if idxS k' ∈ T then BitString.signVal (g (xBas (α k')) y) else 1) *
                  v (β k') y) = 0 := by
              refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
              simp [hkT, hv_zero (β k)]
            rw [hprod0, mul_zero]
      simp_rw [hT_sum]
      rw [Finset.sum_ite_eq' Finset.univ S]
      simp only [Finset.mem_univ, ↓reduceIte]
      split_ifs
      · dsimp [c₀]; ring
      · simp
    let Mfg := communicationMatrix ℝ (composeGadget f g)
    have hsub : ∀ α : Fin d → Fin r',
        (fun y : Fin n → Y ↦ Mfg (rowIn α) y) ∈ LinearMap.range Mfgᵀ.mulVecLin := by
      intro α
      refine ⟨Pi.single (rowIn α) 1, ?_⟩
      ext y; simp [Mfg]
    let rowInRange : (Fin d → Fin r') → LinearMap.range Mfgᵀ.mulVecLin :=
      fun α ↦ ⟨fun y ↦ Mfg (rowIn α) y, hsub α⟩
    have hlinRows : LinearIndependent ℝ rowInRange := by
      rw [Fintype.linearIndependent_iff]
      intro a ha β
      have hsum0 : ∑ α : Fin d → Fin r', a α *
          (∑ y : Fin n → Y,
            communicationMatrix ℝ (composeGadget f g) (rowIn α) y * colVec β y) = 0 := by
        have hy : ∀ y : Fin n → Y, (∑ α : Fin d → Fin r', a α * Mfg (rowIn α) y) = 0 := by
          intro y
          simpa [rowInRange, Submodule.coe_sum, Submodule.coe_smul] using
            congr_fun (congrArg Subtype.val ha) y
        calc
          ∑ α : Fin d → Fin r', a α * (∑ y : Fin n → Y, Mfg (rowIn α) y * colVec β y)
            = ∑ α : Fin d → Fin r', ∑ y : Fin n → Y, a α * Mfg (rowIn α) y * colVec β y := by
              refine Finset.sum_congr rfl fun α _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ ↦ by ring
          _ = ∑ y : Fin n → Y, (∑ α : Fin d → Fin r', a α * Mfg (rowIn α) y) * colVec β y := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y _ ↦ (Finset.sum_mul _ _ _).symm
          _ = ∑ y : Fin n → Y, 0 * colVec β y := by
              refine Finset.sum_congr rfl fun y _ ↦ by rw [hy y]
          _ = 0 := by simp
      simp_rw [hgram] at hsum0
      have hβ : a β * c₀ = 0 := by
        rw [Finset.sum_eq_single β] at hsum0
        · simpa using hsum0
        · intro α _ hne; simp [hne]
        · intro hnot; exact absurd (Finset.mem_univ β) hnot
      exact (mul_eq_zero.mp hβ).resolve_right hc₀_ne
    have hle := hlinRows.fintype_card_le_finrank
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← Matrix.rank,
      Matrix.rank_transpose] at hle
    exact hle

/-- **Lemma `lemma:rank-lb`** (`arXiv:2503.24351`, Section 5) for any non-identically-zero Boolean
function `f` (including `f ≡ true` of degree `0`) on nonempty finite domains:
`(rk_ℝ(g) - 1) ^ deg(f) ≤ rk_ℝ(f ∘ g)`. -/
theorem yang_rank_lifting {n : ℕ} (f : BooleanFunction n) (hf : ∃ z, f z = true)
    {X Y : Type*} [Finite X] [Fintype Y] [Nonempty X] [Nonempty Y] (g : X → Y → Bool) :
    ((communicationMatrix ℝ g).rank - 1) ^ QueryComplexity.degree f ≤
      (communicationMatrix ℝ (composeGadget f g)).rank := by
  classical
  by_cases hd0 : QueryComplexity.degree f = 0
  · rw [hd0, pow_zero]
    -- A Boolean function of degree 0 taking value `true` is identically `true`, so `rk(f ∘ g) ≥ 1`.
    let := Fintype.ofFinite X
    have hconst : ∀ z, f z = true := by
      have hmem := (QueryComplexity.degree_le_iff_mem_lowDegree (f := f) (D := 0)).mp hd0.le
      have hvanish := BitString.mem_lowDegree_iff_fourierCoeff_eq_zero.mp hmem
      obtain ⟨z₀, hz₀⟩ := hf
      have hval : ∀ z, BitString.bitVal ℝ (f z) =
          BitString.fourierCoeff (fun w ↦ BitString.bitVal ℝ (f w)) ∅ := by
        intro z
        rw [← BitString.sum_fourierCoeff_mul_chi (fun w ↦ BitString.bitVal ℝ (f w)) z,
          Finset.sum_eq_single ∅]
        · simp
        · intro S _ hSne
          have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSne)
          rw [hvanish S hpos, zero_mul]
        · simp
      intro z
      have heq : BitString.bitVal ℝ (f z) = BitString.bitVal ℝ (f z₀) :=
        (hval z).trans (hval z₀).symm
      rw [hz₀] at heq
      cases hfz : f z
      · simp [hfz] at heq
      · rfl
    have hne0 : communicationMatrix ℝ (composeGadget f g) ≠ 0 := by
      intro h0
      have hx := congrFun (congrFun h0 (fun _ ↦ Classical.arbitrary X))
        (fun _ ↦ Classical.arbitrary Y)
      simp [composeGadget_apply, hconst] at hx
    by_contra hlt
    have hr0 : (communicationMatrix ℝ (composeGadget f g)).rank = 0 := by omega
    rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at hr0
    apply hne0
    ext x y
    have h1 := congrFun (LinearMap.congr_fun hr0 (Pi.single y 1)) x
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h1
  · exact yang_rank_lifting_of_pos f (Nat.pos_of_ne_zero hd0) g

/-- Edge-case witness showing why `yang_rank_lifting` requires `f` not to be identically `false`:
for `f ≡ false` and any gadget `g`,
`rk_ℝ(f ∘ g) = 0 < 1 = (rk_ℝ(g) - 1) ^ deg(f)`. -/
theorem yang_rank_lifting_const_false_counterexample (n : ℕ) {X Y : Type*} [Fintype Y]
    (g : X → Y → Bool) :
    (communicationMatrix ℝ (composeGadget (fun _ : BitString n ↦ false) g)).rank <
      ((communicationMatrix ℝ g).rank - 1) ^
        QueryComplexity.degree (fun _ : BitString n ↦ false) := by
  have hM0 : communicationMatrix ℝ (composeGadget (fun _ : BitString n ↦ false) g) = 0 := by
    ext x y; simp [composeGadget_apply]
  have hdeg0 : QueryComplexity.degree (fun _ : BitString n ↦ false) = 0 :=
    Nat.eq_zero_of_le_zero
      (QueryComplexity.degree_le_iff_mem_lowDegree.mpr
        (BitString.const_mem_lowDegree 0 (BitString.bitVal ℝ false)))
  rw [hM0, Matrix.rank_zero, hdeg0, pow_zero]
  omega

/-- Degree-rank communication lifting from Lemma `lemma:rank-lb` and `fact_log_rank`:
`deg(f) · log₂(rk_ℝ(g) - 1) ≤ D(f ∘ g)` for `1 ≤ deg(f)` and `2 ≤ rk_ℝ(g)`. -/
theorem yang_degree_cc_lifting {n : ℕ} (f : BooleanFunction n)
    (hd_pos : 1 ≤ QueryComplexity.degree f) {X Y : Type*} [Finite X] [Fintype Y]
    (g : X → Y → Bool) (hr2 : 2 ≤ (communicationMatrix ℝ g).rank) :
    (QueryComplexity.degree f : ℝ) * Real.logb 2 (((communicationMatrix ℝ g).rank - 1 : ℕ) : ℝ) ≤
      ((Protocol.ecomplexityFun (composeGadget f g)).toNat : ℝ) := by
  have hpow : ((communicationMatrix ℝ g).rank - 1) ^ QueryComplexity.degree f ≤
      (communicationMatrix ℝ (composeGadget f g)).rank :=
    yang_rank_lifting_of_pos f hd_pos g
  have hbase_pos : 1 ≤ (communicationMatrix ℝ g).rank - 1 := by omega
  have hpow_pos : (0 : ℝ) <
      ((((communicationMatrix ℝ g).rank - 1) ^ QueryComplexity.degree f : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
  have hpow_r : ((((communicationMatrix ℝ g).rank - 1) ^ QueryComplexity.degree f : ℕ) : ℝ) ≤
      ((communicationMatrix ℝ (composeGadget f g)).rank : ℝ) := by
    exact_mod_cast hpow
  have hlog_pow := Real.logb_le_logb_of_le (b := 2) (by norm_num) hpow_pos hpow_r
  rw [Nat.cast_pow, Real.logb_pow] at hlog_pow
  have hclog_le : Nat.clog 2 (communicationMatrix ℝ (composeGadget f g)).rank ≤
      (Protocol.ecomplexityFun (composeGadget f g)).toNat := by
    have h := fact_log_rank ℝ (composeGadget f g)
    rw [← ENat.natCast_toNat (ecomplexityFun_ne_top _)] at h
    exact Nat.cast_le.mp h
  have hlog_le_clog : Real.logb 2 ((communicationMatrix ℝ (composeGadget f g)).rank : ℝ) ≤
      (Nat.clog 2 (communicationMatrix ℝ (composeGadget f g)).rank : ℝ) := by
    have hrk_pos : (0 : ℝ) < ((communicationMatrix ℝ (composeGadget f g)).rank : ℝ) :=
      hpow_pos.trans_le hpow_r
    have hpow_clog : ((communicationMatrix ℝ (composeGadget f g)).rank : ℝ) ≤
        (2 : ℝ) ^ (Nat.clog 2 (communicationMatrix ℝ (composeGadget f g)).rank) := by
      exact_mod_cast Nat.le_pow_clog (by omega : 1 < 2) _
    have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) hrk_pos hpow_clog
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h
  exact hlog_pow.trans (hlog_le_clog.trans (by exact_mod_cast hclog_le))

/-! ## 2. Corollary `cor` and Rank-Independent / Query-Complexity Lifting -/

/-- **Corollary `cor`** (`arXiv:2503.24351`, Section 1 & Section 5): combining Theorem 1 with
Lemma `lemma:rank-lb` yields universal constants `c₀ ≥ 1` and `c > 0` (`c₀ = 5`, `c = 1 / 376`)
such that for every `f : BooleanFunction n` and finite gadget `g : X → Y → Bool` with `D(g) ≥ c₀`,
`D(f ∘ g) ≥ (s(f) · deg(f)) / (2 s(f) + deg(f)) · c · (D(g) / log₂ rk(g) + log₂ rk(g))`. -/
theorem cor_sensitivity_degree_lifting.{u, v} :
    ∃ c₀ : ℕ, 1 ≤ c₀ ∧ ∃ c : ℝ, 0 < c ∧
      ∀ {n : ℕ} (f : BooleanFunction n) {X : Type u} {Y : Type v} [Finite X] [Fintype Y]
        (g : X → Y → Bool),
        (c₀ : ℕ∞) ≤ Protocol.ecomplexityFun g →
        (((BitString.sensitivity f : ℝ) * (QueryComplexity.degree f : ℝ)) /
            (2 * (BitString.sensitivity f : ℝ) + (QueryComplexity.degree f : ℝ))) *
            (c * (((Protocol.ecomplexityFun g).toNat : ℝ) /
                  Real.logb 2 ((communicationMatrix ℝ g).rank : ℝ) +
                Real.logb 2 ((communicationMatrix ℝ g).rank : ℝ))) ≤
          ((Protocol.ecomplexityFun (composeGadget f g)).toNat : ℝ) := by
  refine ⟨5, by omega, 1 / 376, by norm_num, ?_⟩
  intro n f X Y _ _ g hD
  set s := BitString.sensitivity f
  set d := QueryComplexity.degree f
  set r := (communicationMatrix ℝ g).rank
  set Dg := ((Protocol.ecomplexityFun g).toNat : ℝ)
  set Dfg := ((Protocol.ecomplexityFun (composeGadget f g)).toNat : ℝ)
  by_cases hs0 : s = 0
  · simp [hs0, Dfg]
  by_cases hd0 : d = 0
  · simp [hd0, Dfg]
  have hs_pos : 1 ≤ s := Nat.pos_of_ne_zero hs0
  have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero hd0
  have hr4 : 4 ≤ r := by
    have h := hD.trans (ecomplexityFun_le_rank_add_one ℝ g)
    have hnat : 5 ≤ r + 1 := by exact_mod_cast h
    omega
  have hmain := sensitivity_lifting_field ℝ f g (by omega)
  have hbound1 : (s : ℝ) * ((1 / 376 : ℝ) * Dg / Real.logb 2 (r : ℝ) - Real.logb 2 (r : ℝ)) ≤
      Dfg := hmain.1.trans hmain.2
  have hbound2 : (d : ℝ) * Real.logb 2 ((r - 1 : ℕ) : ℝ) ≤ Dfg :=
    yang_degree_cc_lifting f hd_pos g (by omega)
  -- For `r ≥ 4`, `(r - 1)^4 ≥ r^3`, hence `log₂(r - 1) ≥ (3 / 4) · log₂(r)`.
  have hr_poly : (r : ℝ) ^ 3 ≤ ((r - 1 : ℕ) : ℝ) ^ 4 := by
    have hnat : r ^ 3 ≤ (r - 1) ^ 4 := by
      obtain ⟨t, ht⟩ : ∃ t, r = t + 4 := ⟨r - 4, by omega⟩
      rw [ht]
      have hsub : t + 4 - 1 = t + 3 := by omega
      rw [hsub]
      nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
    exact_mod_cast hnat
  have hlog_rm1 : (3 / 4 : ℝ) * Real.logb 2 (r : ℝ) ≤ Real.logb 2 ((r - 1 : ℕ) : ℝ) := by
    have hr3_pos : (0 : ℝ) < (r : ℝ) ^ 3 := by
      have : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
      positivity
    have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) hr3_pos hr_poly
    rw [Real.logb_pow, Real.logb_pow] at hlog
    push_cast at hlog
    linarith
  have hL_nonneg : 0 ≤ Real.logb 2 (r : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ r))
  have hs_r : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
  have hd_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hdenom_pos : (0 : ℝ) < 2 * (s : ℝ) + (d : ℝ) := by positivity
  have hbound2' : (3 / 4 : ℝ) * (d : ℝ) * Real.logb 2 (r : ℝ) ≤ Dfg := by
    have := mul_le_mul_of_nonneg_left hlog_rm1 hd_r.le
    linarith
  have hcomb : (s : ℝ) * (d : ℝ) *
      ((1 / 376 : ℝ) * (Dg / Real.logb 2 (r : ℝ) + Real.logb 2 (r : ℝ))) ≤
      (2 * (s : ℝ) + (d : ℝ)) * Dfg := by
    have h1 := mul_le_mul_of_nonneg_left hbound1 hd_r.le
    have h2 := mul_le_mul_of_nonneg_left hbound2' (by positivity : (0 : ℝ) ≤ 2 * (s : ℝ))
    have hsd_L : (0 : ℝ) ≤ (s : ℝ) * (d : ℝ) * Real.logb 2 (r : ℝ) := by positivity
    have h1_rew : (d : ℝ) * ((s : ℝ) * ((1 / 376 : ℝ) * Dg / Real.logb 2 (r : ℝ) -
        Real.logb 2 (r : ℝ))) =
        (s : ℝ) * (d : ℝ) * ((1 / 376 : ℝ) * (Dg / Real.logb 2 (r : ℝ))) -
          (s : ℝ) * (d : ℝ) * Real.logb 2 (r : ℝ) := by ring
    have h2_rew : 2 * (s : ℝ) * ((3 / 4 : ℝ) * (d : ℝ) * Real.logb 2 (r : ℝ)) =
        (3 / 2 : ℝ) * ((s : ℝ) * (d : ℝ) * Real.logb 2 (r : ℝ)) := by ring
    linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hdenom_pos]
  linarith

/-- **Rank-independent lifting** (`arXiv:2503.24351`, eq. `eq:rank-ind-lb`): applying AM-GM to
Corollary `cor` removes the rank term completely:
`D(f ∘ g) ≥ (1 / 564) · min(s(f), deg(f)) · √D(g)` whenever `D(g) ≥ 5`. -/
theorem rank_independent_lifting {n : ℕ} (f : BooleanFunction n)
    {X Y : Type*} [Finite X] [Finite Y] (g : X → Y → Bool)
    (hD : (5 : ℕ∞) ≤ Protocol.ecomplexityFun g) :
    (1 / 564 : ℝ) * (min (BitString.sensitivity f) (QueryComplexity.degree f) : ℝ) *
        Real.sqrt ((Protocol.ecomplexityFun g).toNat : ℝ) ≤
      ((Protocol.ecomplexityFun (composeGadget f g)).toNat : ℝ) := by
  let := Fintype.ofFinite Y
  set s := BitString.sensitivity f
  set d := QueryComplexity.degree f
  set r := (communicationMatrix ℝ g).rank
  set Dg := ((Protocol.ecomplexityFun g).toNat : ℝ)
  set Dfg := ((Protocol.ecomplexityFun (composeGadget f g)).toNat : ℝ)
  by_cases hm0 : min s d = 0
  · rw [← Nat.cast_min, hm0]
    simp [Dfg]
  have hs_pos : 1 ≤ s := by omega
  have hd_pos : 1 ≤ d := by omega
  have hr4 : 4 ≤ r := by
    have h := hD.trans (ecomplexityFun_le_rank_add_one ℝ g)
    have hnat : 5 ≤ r + 1 := by exact_mod_cast h
    omega
  have hL_ge1 : (1 : ℝ) ≤ Real.logb 2 (r : ℝ) := by
    have h1 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
    rw [← h1]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast (by omega : 2 ≤ r))
  have hL_pos : 0 < Real.logb 2 (r : ℝ) := by linarith
  -- Reproduce the explicit `c = 1 / 376` bound from Corollary `cor`.
  have hcor : (((s : ℝ) * (d : ℝ)) / (2 * (s : ℝ) + (d : ℝ))) *
      ((1 / 376 : ℝ) * (Dg / Real.logb 2 (r : ℝ) + Real.logb 2 (r : ℝ))) ≤ Dfg := by
    have hmain := sensitivity_lifting_field ℝ f g (by omega)
    have hbound1 : (s : ℝ) * ((1 / 376 : ℝ) * Dg / Real.logb 2 (r : ℝ) - Real.logb 2 (r : ℝ)) ≤
        Dfg := hmain.1.trans hmain.2
    have hbound2 : (d : ℝ) * Real.logb 2 ((r - 1 : ℕ) : ℝ) ≤ Dfg :=
      yang_degree_cc_lifting f hd_pos g (by omega)
    have hr_poly : (r : ℝ) ^ 3 ≤ ((r - 1 : ℕ) : ℝ) ^ 4 := by
      have hnat : r ^ 3 ≤ (r - 1) ^ 4 := by
        obtain ⟨t, ht⟩ : ∃ t, r = t + 4 := ⟨r - 4, by omega⟩
        rw [ht]
        have hsub : t + 4 - 1 = t + 3 := by omega
        rw [hsub]
        nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
      exact_mod_cast hnat
    have hlog_rm1 : (3 / 4 : ℝ) * Real.logb 2 (r : ℝ) ≤ Real.logb 2 ((r - 1 : ℕ) : ℝ) := by
      have hr3_pos : (0 : ℝ) < (r : ℝ) ^ 3 := by
        have : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
        positivity
      have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) hr3_pos hr_poly
      rw [Real.logb_pow, Real.logb_pow] at hlog
      push_cast at hlog
      linarith
    have hs_r : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
    have hd_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    have hdenom_pos : (0 : ℝ) < 2 * (s : ℝ) + (d : ℝ) := by positivity
    have hbound2' : (3 / 4 : ℝ) * (d : ℝ) * Real.logb 2 (r : ℝ) ≤ Dfg := by
      have := mul_le_mul_of_nonneg_left hlog_rm1 hd_r.le
      linarith
    have hcomb : (s : ℝ) * (d : ℝ) *
        ((1 / 376 : ℝ) * (Dg / Real.logb 2 (r : ℝ) + Real.logb 2 (r : ℝ))) ≤
        (2 * (s : ℝ) + (d : ℝ)) * Dfg := by
      have h1 := mul_le_mul_of_nonneg_left hbound1 hd_r.le
      have h2 := mul_le_mul_of_nonneg_left hbound2' (by positivity : (0 : ℝ) ≤ 2 * (s : ℝ))
      have hsd_L : (0 : ℝ) ≤ (s : ℝ) * (d : ℝ) * Real.logb 2 (r : ℝ) := by positivity
      have h1_rew : (d : ℝ) * ((s : ℝ) * ((1 / 376 : ℝ) * Dg / Real.logb 2 (r : ℝ) -
          Real.logb 2 (r : ℝ))) =
          (s : ℝ) * (d : ℝ) * ((1 / 376 : ℝ) * (Dg / Real.logb 2 (r : ℝ))) -
            (s : ℝ) * (d : ℝ) * Real.logb 2 (r : ℝ) := by ring
      have h2_rew : 2 * (s : ℝ) * ((3 / 4 : ℝ) * (d : ℝ) * Real.logb 2 (r : ℝ)) =
          (3 / 2 : ℝ) * ((s : ℝ) * (d : ℝ) * Real.logb 2 (r : ℝ)) := by ring
      linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hdenom_pos]
    linarith
  -- AM-GM: `2 * √Dg ≤ Dg / L + L`.
  have hamgm : 2 * Real.sqrt Dg ≤ Dg / Real.logb 2 (r : ℝ) + Real.logb 2 (r : ℝ) := by
    have hsq : 0 ≤ (Real.sqrt Dg - Real.logb 2 (r : ℝ)) ^ 2 := sq_nonneg _
    have hsq_exp : 2 * Real.sqrt Dg * Real.logb 2 (r : ℝ) ≤ Dg + Real.logb 2 (r : ℝ) ^ 2 := by
      have hDg_nn : 0 ≤ Dg := Nat.cast_nonneg _
      nlinarith [Real.sq_sqrt hDg_nn]
    have hrew : Real.logb 2 (r : ℝ) * (Dg / Real.logb 2 (r : ℝ) + Real.logb 2 (r : ℝ)) =
        Dg + Real.logb 2 (r : ℝ) ^ 2 := by
      field_simp [hL_pos.ne']
    nlinarith
  -- Harmonic-mean bound: `(1 / 3) * min s d ≤ (s * d) / (2 * s + d)`.
  have hharm : (1 / 3 : ℝ) * (min s d : ℝ) ≤ ((s : ℝ) * (d : ℝ)) / (2 * (s : ℝ) + (d : ℝ)) := by
    have hs_r : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
    have hd_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    have hdenom_pos : (0 : ℝ) < 2 * (s : ℝ) + (d : ℝ) := by positivity
    rw [le_div_iff₀ hdenom_pos]
    have hms : min (s : ℝ) (d : ℝ) ≤ (s : ℝ) := min_le_left _ _
    have hmd : min (s : ℝ) (d : ℝ) ≤ (d : ℝ) := min_le_right _ _
    nlinarith
  have hmul := mul_le_mul hharm (mul_le_mul_of_nonneg_left hamgm (by norm_num : (0 : ℝ) ≤ 1 / 376))
    (by positivity) (by positivity)
  linarith

/-- **Decision-tree complexity lifting** (`arXiv:2503.24351`, Section 1): combining
`rank_independent_lifting` with Huang's sensitivity theorem (`√deg(f) ≤ s(f)`) and Midrijānis's
bound (`DT(f) ≤ 2 deg(f)³`) gives `D(f ∘ g) ≥ Ω(DT(f) ^ (1 / 6) · √D(g))`. -/
theorem decisionTree_lifting {n : ℕ} (f : BooleanFunction n)
    {X Y : Type*} [Finite X] [Finite Y] (g : X → Y → Bool)
    (hD : (5 : ℕ∞) ≤ Protocol.ecomplexityFun g) :
    (1 / 564 : ℝ) * (((DecisionTree.complexity f : ℝ) / 2) ^ (1 / 6 : ℝ)) *
        Real.sqrt ((Protocol.ecomplexityFun g).toNat : ℝ) ≤
      ((Protocol.ecomplexityFun (composeGadget f g)).toNat : ℝ) := by
  have hbase := rank_independent_lifting f g hD
  have hhuang : Real.sqrt (QueryComplexity.degree f : ℝ) ≤ (BitString.sensitivity f : ℝ) :=
    QueryComplexity.sqrt_degree_le_sensitivity f
  have hmid : (DecisionTree.complexity f : ℝ) ≤ 2 * (QueryComplexity.degree f : ℝ) ^ 3 := by
    exact_mod_cast DecisionTree.complexity_le_two_mul_degree_pow_three f
  have hmin : ((DecisionTree.complexity f : ℝ) / 2) ^ (1 / 6 : ℝ) ≤
      (min (BitString.sensitivity f) (QueryComplexity.degree f) : ℝ) := by
    have hsqrt_le_d :
        Real.sqrt (QueryComplexity.degree f : ℝ) ≤ (QueryComplexity.degree f : ℝ) := by
      by_cases hd0 : QueryComplexity.degree f = 0
      · simp [hd0]
      · have hd1 : (1 : ℝ) ≤ (QueryComplexity.degree f : ℝ) := by
          exact_mod_cast Nat.pos_of_ne_zero hd0
        calc
          Real.sqrt (QueryComplexity.degree f : ℝ) ≤
              Real.sqrt ((QueryComplexity.degree f : ℝ) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith)
          _ = (QueryComplexity.degree f : ℝ) := Real.sqrt_sq (by linarith)
    have hsqrt_min : Real.sqrt (QueryComplexity.degree f : ℝ) ≤
        (min (BitString.sensitivity f) (QueryComplexity.degree f) : ℝ) :=
      le_min hhuang hsqrt_le_d
    have hsixth : ((DecisionTree.complexity f : ℝ) / 2) ^ (1 / 6 : ℝ) ≤
        Real.sqrt (QueryComplexity.degree f : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      have hdiv : (DecisionTree.complexity f : ℝ) / 2 ≤ (QueryComplexity.degree f : ℝ) ^ 3 := by
        linarith
      have hpow := Real.rpow_le_rpow (by positivity) hdiv (by norm_num : (0 : ℝ) ≤ 1 / 6)
      have hrhs : ((QueryComplexity.degree f : ℝ) ^ 3) ^ (1 / 6 : ℝ) =
          (QueryComplexity.degree f : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast (QueryComplexity.degree f : ℝ) 3,
          ← Real.rpow_mul (Nat.cast_nonneg _)]
        norm_num
      rwa [hrhs] at hpow
    exact hsixth.trans hsqrt_min
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hmin (by norm_num : (0 : ℝ) ≤ 1 / 564))
    (Real.sqrt_nonneg _)).trans hbase

/-- **Disjunction (`OR_n`) lifting** (`arXiv:2503.24351`, Section 1): since `s(OR_n) = deg(OR_n) =
n` for `OR_n = Cslib.threshold n 1`, `D(OR_n ∘ g) ≥ (1 / 564) · n · √D(g)` whenever `D(g) ≥ 5`. -/
theorem or_lifting (n : ℕ) {X Y : Type*} [Finite X] [Finite Y] (g : X → Y → Bool)
    (hD : (5 : ℕ∞) ≤ Protocol.ecomplexityFun g) :
    (1 / 564 : ℝ) * (n : ℝ) * Real.sqrt ((Protocol.ecomplexityFun g).toNat : ℝ) ≤
      ((Protocol.ecomplexityFun (composeGadget (threshold n 1) g)).toNat : ℝ) := by
  have hdeg : QueryComplexity.degree (threshold n 1) = n :=
    QueryComplexity.degree_threshold_one_right
  have hsens : BitString.sensitivity (threshold n 1) = n := by
    apply le_antisymm (BitString.sensitivity_le_card _)
    have h0 := QueryComplexity.sensitivityAt_threshold_one_right (n := n)
    exact h0.ge.trans (BitString.sensitivityAt_le_sensitivity (threshold n 1) 0)
  have h := rank_independent_lifting (threshold n 1) g hD
  simpa [hdeg, hsens] using h

end Papers.arxiv_2503_24351
