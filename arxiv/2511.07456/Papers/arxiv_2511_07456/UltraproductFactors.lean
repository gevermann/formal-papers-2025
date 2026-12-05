module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilijas Farah, "Games in the matrix:
   Director's cut", arXiv:2511.07456 (v1), https://arxiv.org/abs/2511.07456v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom
public import Papers.arxiv_2511_07456.TracialUltraproduct

import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Data.Rat.Denumerable
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Question 4.1 and the Continuum Hypothesis for Tracial Matrix Ultraproducts

This module formalizes the model-theoretic analysis of Question 4.1 in
Section 4.1 (`\subsection{Ultraproducts}`, lines 470--490) of Ilijas Farah, *Games in the matrix:
Director's cut* (`arXiv:2511.07456v1`).

## Main declarations

- `TracialElemEquiv`, `Question41`: elementary equivalence and `*`-isomorphism of tracial matrix
  ultraproducts `TracialMatrixUltraproduct U` across nonprincipal ultrafilters `U` on `ℕ`.
- `TracialMatrixFormula.evalTracial_starAlgEquiv`,
  `TracialMatrixSentence.evalTracial_starAlgEquiv`: invariance of tracial continuous logic
  evaluation under `*`-isomorphisms (via trace uniqueness).
- `cauchySeq_evalMatrix_iff_forall_tracialElemEquiv`: equivalence between asymptotic convergence
  of `m ↦ σ.evalMatrix m` for every continuous tracial sentence `σ` and elementary equivalence
  of all nonprincipal tracial matrix ultraproducts.
- `not_question41_of_not_forall_tracialElemEquiv`: failure of elementary equivalence refutes
  Question 4.1 (`¬ Question41`).
- `continuumHypothesis_imp_forall_tracialElemEquiv_iff_question41`: under
  `Cardinal.ContinuumHypothesis`, countable saturation and transfinite back-and-forth of length
  `ω₁ = 𝔠` establish that all nonprincipal tracial matrix ultraproducts are `*`-isomorphic if
  and only if they are elementarily equivalent.
-/

public section

noncomputable section

open Filter CStarAlgebra
open scoped Topology Matrix ComplexOrder MatrixOrder CStarAlgebra Papers.arxiv_2511_07456

namespace Papers.arxiv_2511_07456

/-! ### Question 4.1 and Continuum Hypothesis -/

section Question41AndCH

private lemma tracialL2NormCStar_neg {A : Type*} [CStarAlgebra A] [PartialOrder A]
    (τ : A →ₚ[ℂ] ℂ) (x : A) :
    tracialL2NormCStar τ (-x) = tracialL2NormCStar τ x := by
  simp [tracialL2NormCStar_def]

private lemma eq_zero_of_tracialL2NormCStar_eq_zero {U : Ultrafilter ℕ}
    {x : TracialMatrixUltraproduct U}
    (h0 : tracialL2NormCStar (tracialUltraproductTrace U) x = 0) : x = 0 := by
  apply isFaithful_tracialUltraproductTrace U
  have hnn := ((tracialUltraproductTrace U).map_nonneg (star_mul_self_nonneg x)).1
  have hsq := congrArg (· ^ 2) h0
  rw [tracialL2NormCStar_def, Real.sq_sqrt hnn, sq, mul_zero] at hsq
  exact Complex.ext hsq ((tracialUltraproductTrace U).map_nonneg (star_mul_self_nonneg x)).2.symm

/-- Two ultrafilters `U, V` on `ℕ` have elementarily equivalent tracial matrix ultraproducts. -/
def TracialElemEquiv (U V : Ultrafilter ℕ) : Prop :=
  ∀ σ : TracialMatrixSentence, σ.evalTracial U = σ.evalTracial V

/-- **Question 4.1**: Are `TracialMatrixUltraproduct U` and
`TracialMatrixUltraproduct V` `*`-isomorphic for all nonprincipal ultrafilters `U, V` on `ℕ`? -/
def Question41 : Prop :=
  ∀ U V : Ultrafilter ℕ, IsNonprincipal U → IsNonprincipal V →
    Nonempty (TracialMatrixUltraproduct U ≃⋆ₐ[ℂ] TracialMatrixUltraproduct V)

/-- Every unital `*`-algebra isomorphism `Φ : TracialMatrixUltraproduct U ≃⋆ₐ[ℂ]
TracialMatrixUltraproduct V` preserves the unique tracial state, the tracial `L^2`-norm, and the
evaluation of every continuous tracial formula and sentence. -/
theorem TracialMatrixFormula.evalTracial_starAlgEquiv {U V : Ultrafilter ℕ}
    (Φ : TracialMatrixUltraproduct U ≃⋆ₐ[ℂ] TracialMatrixUltraproduct V) {n : ℕ}
    (φ : TracialMatrixFormula n) (ρ : Fin n → TracialMatrixUltraproduct U) :
    φ.evalTracial V (Φ ∘ ρ) = φ.evalTracial U ρ := by
  let τ_pull : TracialMatrixUltraproduct U →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀
    { toFun := fun x ↦ tracialUltraproductTrace V (Φ x)
      map_add' := fun x y ↦ by rw [map_add, map_add]
      map_smul' := fun c x ↦ by rw [map_smul, map_smul, RingHom.id_apply] }
    fun x hx ↦ by
      obtain ⟨y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
      change 0 ≤ tracialUltraproductTrace V (Φ (star y * y)); rw [map_mul Φ, map_star Φ]
      exact (tracialUltraproductTrace V).map_nonneg (star_mul_self_nonneg (Φ y))
  have htrace : τ_pull = tracialUltraproductTrace U :=
    eq_tracialUltraproductTrace_of_isTracialState U τ_pull
      ⟨by change tracialUltraproductTrace V (Φ 1) = 1; rw [map_one]
          exact (isTracialState_tracialUltraproductTrace V).map_one,
       fun x y ↦ by
          change tracialUltraproductTrace V (Φ (x * y)) = tracialUltraproductTrace V (Φ (y * x))
          rw [map_mul Φ, map_mul Φ]
          exact (isTracialState_tracialUltraproductTrace V).map_mul_comm (Φ x) (Φ y)⟩
  have hL2 : ∀ x : TracialMatrixUltraproduct U,
      tracialL2NormCStar (tracialUltraproductTrace V) (Φ x) =
        tracialL2NormCStar (tracialUltraproductTrace U) x := fun x ↦ by
    rw [tracialL2NormCStar_def, tracialL2NormCStar_def, ← map_star Φ, ← map_mul Φ]
    exact congrArg (fun z : ℂ ↦ Real.sqrt z.re) (DFunLike.congr_fun htrace (star x * x))
  have hnorm : ∀ x : TracialMatrixUltraproduct U, ‖Φ x‖ = ‖x‖ := fun x ↦
    NonUnitalStarAlgHom.norm_map Φ.toNonUnitalStarAlgHom (EquivLike.injective Φ) x
  induction φ with
  | hsNorm t => rw [evalTracial, evalTracial, ← CStarTerm.equiv_eval Φ ρ t, hL2]
  | connective f _ ψ ih => simp only [evalTracial]; congr 1; ext i; exact ih i ρ
  | sSup ψ ih | sInf ψ ih =>
    simp only [evalTracial]; congr 1; ext r; constructor
    · rintro ⟨q, hq, rfl⟩; refine ⟨Φ.symm q, ?_, ?_⟩
      · change ‖Φ.symm q‖ ≤ 1
        have hq' := hnorm (Φ.symm q); rw [Φ.apply_symm_apply] at hq'; rw [← hq']; exact hq
      · dsimp only
        have hcomp : Fin.cons q (Φ ∘ ρ) = Φ ∘ Fin.cons (Φ.symm q) ρ := by
          ext k; refine Fin.cases ?_ ?_ k <;> simp
        rw [hcomp, ih]
    · rintro ⟨x, hx, rfl⟩; refine ⟨Φ x, by change ‖Φ x‖ ≤ 1; rw [hnorm]; exact hx, ?_⟩
      dsimp only
      have hcomp : Fin.cons (Φ x) (Φ ∘ ρ) = Φ ∘ Fin.cons x ρ := by
        ext k; refine Fin.cases ?_ ?_ k <;> simp
      rw [hcomp, ih]

theorem TracialMatrixSentence.evalTracial_starAlgEquiv {U V : Ultrafilter ℕ}
    (Φ : TracialMatrixUltraproduct U ≃⋆ₐ[ℂ] TracialMatrixUltraproduct V)
    (σ : TracialMatrixSentence) : σ.evalTracial V = σ.evalTracial U := by
  have h : (Φ ∘ (Fin.elim0 : Fin 0 → TracialMatrixUltraproduct U)) = Fin.elim0 :=
    funext fun k ↦ k.elim0
  simpa only [evalTracial, h] using TracialMatrixFormula.evalTracial_starAlgEquiv Φ σ Fin.elim0

private def cauchyCounterPair (σ : TracialMatrixSentence) (ε : ℝ)
    (hstep : ∀ M : ℕ, ∃ m l : ℕ, M ≤ min m l ∧ ε < |σ.evalMatrix m - σ.evalMatrix l|) :
    ℕ → ℕ × ℕ
  | 0 => (⟨(hstep 0).choose, (hstep 0).choose_spec.choose⟩ : ℕ × ℕ)
  | k + 1 =>
    let M := max (cauchyCounterPair σ ε hstep k).1 (cauchyCounterPair σ ε hstep k).2 + 1
    ⟨(hstep M).choose, (hstep M).choose_spec.choose⟩

/-- All nonprincipal tracial matrix ultraproducts are elementarily equivalent if and only if
`m ↦ σ.evalMatrix m` is Cauchy as `m → ∞` for every continuous tracial sentence `σ`. -/
theorem cauchySeq_evalMatrix_iff_forall_tracialElemEquiv :
    (∀ (σ : TracialMatrixSentence) (ε : ℝ), 0 < ε →
      ∃ M : ℕ, ∀ m l : ℕ, M ≤ min m l → |σ.evalMatrix m - σ.evalMatrix l| ≤ ε) ↔
    (∀ U V : Ultrafilter ℕ, IsNonprincipal U → IsNonprincipal V → TracialElemEquiv U V) := by
  constructor
  · intro hcauchy U V hU hV σ; refine eq_of_forall_dist_le fun ε hε ↦ ?_
    obtain ⟨M, hM⟩ := hcauchy σ (ε / 2) (half_pos hε)
    have hClose : ∀ W : Ultrafilter ℕ, IsNonprincipal W →
        |σ.evalTracial W - σ.evalMatrix M| ≤ ε / 2 := fun W hW ↦ by
      refine isClosed_Iic.mem_of_tendsto ((continuous_abs.tendsto _).comp
        ((σ.tendsto_eval_tracialUltraproduct W).sub tendsto_const_nhds)) ?_
      filter_upwards [isNonprincipal_iff_le_cofinite.mp hW
        (Nat.cofinite_eq_atTop ▸ Filter.eventually_ge_atTop M)] with m hm
      exact hM m M (le_min hm le_rfl)
    rw [Real.dist_eq, show σ.evalTracial U - σ.evalTracial V =
      (σ.evalTracial U - σ.evalMatrix M) - (σ.evalTracial V - σ.evalMatrix M) by abel]
    exact (abs_sub _ _).trans (by linarith [hClose U hU, hClose V hV])
  · intro hequiv; by_contra hnot; push Not at hnot; obtain ⟨σ, ε, hε, hstep⟩ := hnot
    let recPair := cauchyCounterPair σ ε hstep
    have hspec0 := (hstep 0).choose_spec.choose_spec
    have hspecS : ∀ k : ℕ,
        max (recPair k).1 (recPair k).2 + 1 ≤ (recPair (k + 1)).1 ∧
        max (recPair k).1 (recPair k).2 + 1 ≤ (recPair (k + 1)).2 ∧
        ε < |σ.evalMatrix (recPair (k + 1)).1 - σ.evalMatrix (recPair (k + 1)).2| := fun k ↦ by
      obtain ⟨hmin, hgt⟩ := (hstep (max (recPair k).1 (recPair k).2 + 1)).choose_spec.choose_spec
      exact ⟨(le_min_iff.mp hmin).1, (le_min_iff.mp hmin).2, hgt⟩
    have hf_mono : StrictMono (fun k ↦ (recPair k).1) := strictMono_nat_of_lt_succ fun k ↦
      lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_left _ _)) (hspecS k).1
    have hg_mono : StrictMono (fun k ↦ (recPair k).2) := strictMono_nat_of_lt_succ fun k ↦
      lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_right _ _)) (hspecS k).2.1
    have hdiff : ∀ k : ℕ, ε < |σ.evalMatrix (recPair k).1 - σ.evalMatrix (recPair k).2| := by
      rintro (_ | k)
      · exact hspec0.2
      · exact (hspecS k).2.2
    obtain ⟨r₁, -, φ₁, hφ₁_mono, hφ₁_tend⟩ :=
      (isCompact_Icc (a := -σ.evalBound) (b := σ.evalBound)).tendsto_subseq
        (x := fun k ↦ σ.evalMatrix (recPair k).1)
        fun k ↦ abs_le.mp (σ.abs_evalMatrix_le_evalBound (recPair k).1 (fun i ↦ i.elim0))
    obtain ⟨r₂, -, φ₂, hφ₂_mono, hφ₂_tend⟩ :=
      (isCompact_Icc (a := -σ.evalBound) (b := σ.evalBound)).tendsto_subseq
        (x := fun k ↦ σ.evalMatrix (recPair (φ₁ k)).2)
        fun k ↦ abs_le.mp (σ.abs_evalMatrix_le_evalBound (recPair (φ₁ k)).2 (fun i ↦ i.elim0))
    have hφ₁_lim : Tendsto (fun k ↦ σ.evalMatrix (recPair (φ₁ (φ₂ k))).1) atTop (nhds r₁) :=
      hφ₁_tend.comp hφ₂_mono.tendsto_atTop
    have hφ₂_lim : Tendsto (fun k ↦ σ.evalMatrix (recPair (φ₁ (φ₂ k))).2) atTop (nhds r₂) :=
      hφ₂_tend
    have hdist_ge : ε ≤ |r₁ - r₂| :=
      isClosed_Ici.mem_of_tendsto ((continuous_abs.tendsto _).comp (hφ₁_lim.sub hφ₂_lim))
        (Eventually.of_forall fun k ↦ by
          dsimp only [Function.comp_apply]; exact (hdiff (φ₁ (φ₂ k))).le)
    let U := Ultrafilter.of (Filter.map (fun k ↦ (recPair (φ₁ (φ₂ k))).1) atTop)
    let V := Ultrafilter.of (Filter.map (fun k ↦ (recPair (φ₁ (φ₂ k))).2) atTop)
    have hU_nonp : IsNonprincipal U := by
      rw [isNonprincipal_iff_le_cofinite, Nat.cofinite_eq_atTop]
      exact (Ultrafilter.of_le _).trans (hf_mono.comp (hφ₁_mono.comp hφ₂_mono)).tendsto_atTop
    have hV_nonp : IsNonprincipal V := by
      rw [isNonprincipal_iff_le_cofinite, Nat.cofinite_eq_atTop]
      exact (Ultrafilter.of_le _).trans (hg_mono.comp (hφ₁_mono.comp hφ₂_mono)).tendsto_atTop
    have hU_val : σ.evalTracial U = r₁ := by
      rw [σ.eval_tracialUltraproduct U]
      exact ((Filter.tendsto_map' hφ₁_lim).mono_left (Ultrafilter.of_le _)).limUnder_eq
    have hV_val : σ.evalTracial V = r₂ := by
      rw [σ.eval_tracialUltraproduct V]
      exact ((Filter.tendsto_map' hφ₂_lim).mono_left (Ultrafilter.of_le _)).limUnder_eq
    have heq := hequiv U V hU_nonp hV_nonp σ
    rw [hU_val, hV_val] at heq; rw [heq, sub_self, abs_zero] at hdist_ge; linarith

/-- If not all nonprincipal tracial matrix ultraproducts are elementarily equivalent, then
`Question41` fails (`¬ Question41`). -/
theorem not_question41_of_not_forall_tracialElemEquiv
    (h : ¬ ∀ U V : Ultrafilter ℕ, IsNonprincipal U → IsNonprincipal V → TracialElemEquiv U V) :
    ¬ Question41 := fun hq ↦ h fun U V hU hV σ ↦ by
  obtain ⟨Φ⟩ := hq U V hU hV; exact (σ.evalTracial_starAlgEquiv Φ).symm

private inductive RatTerm (n : ℕ) : Type
  | var (k : Fin n) : RatTerm n | zero : RatTerm n | one : RatTerm n
  | add (t₁ t₂ : RatTerm n) : RatTerm n | neg (t : RatTerm n) : RatTerm n
  | mul (t₁ t₂ : RatTerm n) : RatTerm n | star (t : RatTerm n) : RatTerm n
  | smul (a b : ℚ) (t : RatTerm n) : RatTerm n

private def encodeRatTerm {n : ℕ} : RatTerm n → ℕ
  | .var k => Nat.pair 0 k.1 | .zero => Nat.pair 1 0 | .one => Nat.pair 2 0
  | .add t₁ t₂ => Nat.pair 3 (Nat.pair (encodeRatTerm t₁) (encodeRatTerm t₂))
  | .neg t => Nat.pair 4 (encodeRatTerm t)
  | .mul t₁ t₂ => Nat.pair 5 (Nat.pair (encodeRatTerm t₁) (encodeRatTerm t₂))
  | .star t => Nat.pair 6 (encodeRatTerm t)
  | .smul a b t => Nat.pair 7 (Nat.pair (Encodable.encode (a, b)) (encodeRatTerm t))

private lemma encodeRatTerm_injective {n : ℕ} : Function.Injective (@encodeRatTerm n) := by
  intro t₁; induction t₁ with
  | var _ => rintro (_ | _ | _ | _ | _ | _ | _ | _) h <;> simp_all [encodeRatTerm, Fin.ext_iff]
  | zero | one => rintro (_ | _ | _ | _ | _ | _ | _ | _) h <;> simp_all [encodeRatTerm]
  | add _ _ iha ihb | mul _ _ iha ihb =>
    rintro (_ | _ | _ | _ | _ | _ | _ | _) h <;>
      simp only [encodeRatTerm, Nat.pair_eq_pair, RatTerm.add.injEq, RatTerm.mul.injEq,
        true_and] at h ⊢
    all_goals first | exact absurd h.1 (by decide) | exact ⟨iha h.1, ihb h.2⟩
  | neg _ iha | star _ iha =>
    rintro (_ | _ | _ | _ | _ | _ | _ | _) h <;>
      simp only [encodeRatTerm, Nat.pair_eq_pair, RatTerm.neg.injEq, RatTerm.star.injEq,
        true_and] at h ⊢
    all_goals first | exact absurd h.1 (by decide) | exact iha h
  | smul _ _ _ iht =>
    rintro (_ | _ | _ | _ | _ | _ | _ | _) h <;>
      simp only [encodeRatTerm, Nat.pair_eq_pair, Encodable.encode_inj, Prod.mk.injEq,
        RatTerm.smul.injEq, true_and] at h ⊢
    all_goals first | exact absurd h.1 (by decide) | exact ⟨h.1.1, h.1.2, iht h.2⟩

private instance instCountableRatTerm (n : ℕ) : Countable (RatTerm n) :=
  Function.Injective.countable (@encodeRatTerm_injective n)

private def RatTerm.toCStarTerm {n : ℕ} : RatTerm n → CStarTerm n
  | .var k => .var k | .zero => .zero | .one => .one
  | .add t₁ t₂ => .add t₁.toCStarTerm t₂.toCStarTerm | .neg t => .neg t.toCStarTerm
  | .mul t₁ t₂ => .mul t₁.toCStarTerm t₂.toCStarTerm | .star t => .star t.toCStarTerm
  | .smul a b t => .smul ((a : ℂ) + (b : ℂ) * Complex.I) t.toCStarTerm

private inductive RatFormula : ℕ → Type
  | hsNorm {n : ℕ} (t : RatTerm n) : RatFormula n | const {n : ℕ} (q : ℚ) : RatFormula n
  | add {n : ℕ} (φ ψ : RatFormula n) : RatFormula n
  | sub {n : ℕ} (φ ψ : RatFormula n) : RatFormula n
  | smul {n : ℕ} (q : ℚ) (φ : RatFormula n) : RatFormula n
  | abs {n : ℕ} (φ : RatFormula n) : RatFormula n
  | max {n : ℕ} (φ ψ : RatFormula n) : RatFormula n
  | min {n : ℕ} (φ ψ : RatFormula n) : RatFormula n
  | sSup {n : ℕ} (φ : RatFormula (n + 1)) : RatFormula n
  | sInf {n : ℕ} (φ : RatFormula (n + 1)) : RatFormula n

private def encodeRatFormula : ∀ {n : ℕ}, RatFormula n → ℕ
  | _, .hsNorm t => Nat.pair 0 (encodeRatTerm t) | _, .const q => Nat.pair 1 (Encodable.encode q)
  | _, .add φ ψ => Nat.pair 2 (Nat.pair (encodeRatFormula φ) (encodeRatFormula ψ))
  | _, .sub φ ψ => Nat.pair 3 (Nat.pair (encodeRatFormula φ) (encodeRatFormula ψ))
  | _, .smul q φ => Nat.pair 4 (Nat.pair (Encodable.encode q) (encodeRatFormula φ))
  | _, .abs φ => Nat.pair 5 (encodeRatFormula φ)
  | _, .max φ ψ => Nat.pair 6 (Nat.pair (encodeRatFormula φ) (encodeRatFormula ψ))
  | _, .min φ ψ => Nat.pair 7 (Nat.pair (encodeRatFormula φ) (encodeRatFormula ψ))
  | _, .sSup φ => Nat.pair 8 (encodeRatFormula φ) | _, .sInf φ => Nat.pair 9 (encodeRatFormula φ)

private lemma encodeRatFormula_injective :
    ∀ {n : ℕ} (φ ψ : RatFormula n), encodeRatFormula φ = encodeRatFormula ψ → φ = ψ := by
  intro n φ; induction φ with
  | hsNorm _ =>
    rintro (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) h <;>
      simp_all [encodeRatFormula, encodeRatTerm_injective.eq_iff]
  | const _ => rintro (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) h <;> simp_all [encodeRatFormula]
  | add _ _ ih₁ ih₂ | sub _ _ ih₁ ih₂ | max _ _ ih₁ ih₂ | min _ _ ih₁ ih₂ =>
    rintro (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) h <;>
      simp only [encodeRatFormula, Nat.pair_eq_pair, RatFormula.add.injEq, RatFormula.sub.injEq,
        RatFormula.max.injEq, RatFormula.min.injEq, true_and] at h ⊢
    all_goals first | exact absurd h.1 (by decide) | exact ⟨ih₁ _ h.1, ih₂ _ h.2⟩
  | smul _ _ ih₁ =>
    rintro (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) h <;>
      simp only [encodeRatFormula, Nat.pair_eq_pair, Encodable.encode_inj, RatFormula.smul.injEq,
        true_and] at h ⊢
    all_goals first | exact absurd h.1 (by decide) | exact ⟨h.1, ih₁ _ h.2⟩
  | abs _ ih₁ | sSup _ ih₁ | sInf _ ih₁ =>
    rintro (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) h <;>
      simp only [encodeRatFormula, Nat.pair_eq_pair, RatFormula.abs.injEq, RatFormula.sSup.injEq,
        RatFormula.sInf.injEq, true_and] at h ⊢
    all_goals first | exact absurd h.1 (by decide) | exact ih₁ _ h

private instance instCountableRatFormula (n : ℕ) : Countable (RatFormula n) :=
  Function.Injective.countable fun _ _ h ↦ encodeRatFormula_injective _ _ h

private def RatFormula.toTracial {n : ℕ} : RatFormula n → TracialMatrixFormula n
  | .hsNorm t => .hsNorm t.toCStarTerm
  | .const q => .connective (m := 0) (fun _ ↦ (q : ℝ)) continuous_const Fin.elim0
  | .add φ ψ => .connective (m := 2) (fun x ↦ x 0 + x 1)
      ((continuous_apply 0).add (continuous_apply 1)) ![φ.toTracial, ψ.toTracial]
  | .sub φ ψ => .connective (m := 2) (fun x ↦ x 0 - x 1)
      ((continuous_apply 0).sub (continuous_apply 1)) ![φ.toTracial, ψ.toTracial]
  | .smul q φ => .connective (m := 1) (fun x ↦ (q : ℝ) * x 0)
      (continuous_const.mul (continuous_apply 0)) ![φ.toTracial]
  | .abs φ => .connective (m := 1) (fun x ↦ |x 0|)
      (continuous_abs.comp (continuous_apply 0)) ![φ.toTracial]
  | .max φ ψ => .connective (m := 2) (fun x ↦ Max.max (x 0) (x 1))
      ((continuous_apply 0).max (continuous_apply 1)) ![φ.toTracial, ψ.toTracial]
  | .min φ ψ => .connective (m := 2) (fun x ↦ Min.min (x 0) (x 1))
      ((continuous_apply 0).min (continuous_apply 1)) ![φ.toTracial, ψ.toTracial]
  | .sSup φ => .sSup φ.toTracial | .sInf φ => .sInf φ.toTracial

private def RatTerm.substNone {n m : ℕ} (s : Fin n → Fin (m + 1)) : RatTerm n → RatTerm (m + 1)
  | .var k => .var (s k) | .zero => .zero | .one => .one
  | .add t₁ t₂ => .add (t₁.substNone s) (t₂.substNone s) | .neg t => .neg (t.substNone s)
  | .mul t₁ t₂ => .mul (t₁.substNone s) (t₂.substNone s) | .star t => .star (t.substNone s)
  | .smul a b t => .smul a b (t.substNone s)

private lemma RatTerm.eval_substNone (A : Type*) [CStarAlgebra A] {n m : ℕ}
    (s : Fin n → Fin (m + 1)) (ρ : Fin (m + 1) → A) (t : RatTerm n) :
    (t.substNone s).toCStarTerm.eval A ρ = t.toCStarTerm.eval A (ρ ∘ s) := by
  induction t <;> simp_all [RatTerm.substNone, RatTerm.toCStarTerm]

private def liftFinSucc {n m : ℕ} (s : Fin n → Fin (m + 1)) : Fin (n + 1) → Fin ((m + 1) + 1) :=
  Fin.cases 0 (fun k ↦ (s k).succ)

private def RatFormula.substNone :
    ∀ {n m : ℕ}, (Fin n → Fin (m + 1)) → RatFormula n → RatFormula (m + 1)
  | _, _, s, .hsNorm t => .hsNorm (t.substNone s) | _, _, _, .const q => .const q
  | _, _, s, .add φ ψ => .add (φ.substNone s) (ψ.substNone s)
  | _, _, s, .sub φ ψ => .sub (φ.substNone s) (ψ.substNone s)
  | _, _, s, .smul q φ => .smul q (φ.substNone s) | _, _, s, .abs φ => .abs (φ.substNone s)
  | _, _, s, .max φ ψ => .max (φ.substNone s) (ψ.substNone s)
  | _, _, s, .min φ ψ => .min (φ.substNone s) (ψ.substNone s)
  | _, _, s, .sSup φ => .sSup (φ.substNone (liftFinSucc s))
  | _, _, s, .sInf φ => .sInf (φ.substNone (liftFinSucc s))

private lemma RatFormula.evalTracial_substNone (U : Ultrafilter ℕ) :
    ∀ {n m : ℕ} (s : Fin n → Fin (m + 1)) (ρ : Fin (m + 1) → TracialMatrixUltraproduct U)
      (φ : RatFormula n),
      (φ.substNone s).toTracial.evalTracial U ρ = φ.toTracial.evalTracial U (ρ ∘ s)
  | _, _, s, ρ, .hsNorm _ => by
    simp only [RatFormula.substNone, RatFormula.toTracial, TracialMatrixFormula.evalTracial,
      RatTerm.eval_substNone]
  | _, _, _, _, .const _ => rfl
  | _, _, s, ρ, .add φ ψ | _, _, s, ρ, .sub φ ψ | _, _, s, ρ, .max φ ψ | _, _, s, ρ, .min φ ψ => by
    simp only [RatFormula.substNone, RatFormula.toTracial, TracialMatrixFormula.evalTracial,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [φ.evalTracial_substNone, ψ.evalTracial_substNone]
  | _, _, s, ρ, .smul _ φ | _, _, s, ρ, .abs φ => by
    simp only [RatFormula.substNone, RatFormula.toTracial, TracialMatrixFormula.evalTracial,
      Matrix.cons_val_zero]; rw [φ.evalTracial_substNone]
  | _, _, s, ρ, .sSup φ | _, _, s, ρ, .sInf φ => by
    have hcomp : ∀ q, Fin.cons q ρ ∘ liftFinSucc s = Fin.cons q (ρ ∘ s) := fun q ↦ by
      ext k; exact Fin.cases rfl (fun _ ↦ rfl) k
    simp only [RatFormula.substNone, RatFormula.toTracial, TracialMatrixFormula.evalTracial_sSup,
      TracialMatrixFormula.evalTracial_sInf]
    congr 1; ext r; constructor <;>
      · rintro ⟨q, hq, rfl⟩; refine ⟨q, hq, ?_⟩; dsimp only; rw [φ.evalTracial_substNone, hcomp]

private lemma RatFormula.evalMatrix_substNone (d : ℕ) :
    ∀ {n m : ℕ} (s : Fin n → Fin (m + 1))
      (ρ : Fin (m + 1) → Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (φ : RatFormula n),
      (φ.substNone s).toTracial.evalMatrix d ρ = φ.toTracial.evalMatrix d (ρ ∘ s)
  | _, _, s, ρ, .hsNorm _ => by
    simp only [RatFormula.substNone, RatFormula.toTracial, TracialMatrixFormula.evalMatrix,
      RatTerm.eval_substNone]; rfl
  | _, _, _, _, .const _ => rfl
  | _, _, s, ρ, .add φ ψ | _, _, s, ρ, .sub φ ψ | _, _, s, ρ, .max φ ψ | _, _, s, ρ, .min φ ψ => by
    simp only [RatFormula.substNone, RatFormula.toTracial, TracialMatrixFormula.evalMatrix,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [φ.evalMatrix_substNone, ψ.evalMatrix_substNone]
  | _, _, s, ρ, .smul _ φ | _, _, s, ρ, .abs φ => by
    simp only [RatFormula.substNone, RatFormula.toTracial, TracialMatrixFormula.evalMatrix,
      Matrix.cons_val_zero]; rw [φ.evalMatrix_substNone]
  | _, _, s, ρ, .sSup φ | _, _, s, ρ, .sInf φ => by
    have hcomp : ∀ a, Fin.cons a ρ ∘ liftFinSucc s = Fin.cons a (ρ ∘ s) := fun a ↦ by
      ext k; exact Fin.cases rfl (fun _ ↦ rfl) k
    simp only [RatFormula.substNone, RatFormula.toTracial, TracialMatrixFormula.evalMatrix_sSup,
      TracialMatrixFormula.evalMatrix_sInf]
    congr 1; ext r; constructor <;>
      · rintro ⟨a, ha, rfl⟩; refine ⟨a, ha, ?_⟩; dsimp only; rw [φ.evalMatrix_substNone d, hcomp]

private def IsPartialElem (U V : Ultrafilter ℕ) {ι : Type*}
    (u : ι → {x : TracialMatrixUltraproduct U // ‖x‖ ≤ 1})
    (v : ι → {y : TracialMatrixUltraproduct V // ‖y‖ ≤ 1}) : Prop :=
  ∀ (n : ℕ) (idx : Fin n → ι) (φ : RatFormula n),
    φ.toTracial.evalTracial U (fun k ↦ (u (idx k)).1) =
      φ.toTracial.evalTracial V (fun k ↦ (v (idx k)).1)

private lemma isPartialElem_option {U V : Ultrafilter ℕ} {ι : Type*}
    {u : ι → {x : TracialMatrixUltraproduct U // ‖x‖ ≤ 1}}
    {v : ι → {y : TracialMatrixUltraproduct V // ‖y‖ ≤ 1}}
    {a : {x : TracialMatrixUltraproduct U // ‖x‖ ≤ 1}}
    {b : {y : TracialMatrixUltraproduct V // ‖y‖ ≤ 1}}
    (hab : ∀ (n : ℕ) (idx : Fin n → ι) (ψ : RatFormula (n + 1)),
      ψ.toTracial.evalTracial U (Fin.cons a.1 (fun k ↦ (u (idx k)).1)) =
        ψ.toTracial.evalTracial V (Fin.cons b.1 (fun k ↦ (v (idx k)).1))) :
    IsPartialElem U V (fun o ↦ Option.elim o a u) (fun o ↦ Option.elim o b v) := by
  intro n idx φ; by_cases hι : Nonempty ι
  · obtain ⟨i₀⟩ := hι
    let s : Fin n → Fin (n + 1) := fun k ↦ (idx k).elim 0 (fun _ ↦ k.succ)
    let idx' : Fin n → ι := fun k ↦ (idx k).elim i₀ id
    have hu : (fun k ↦ (Option.elim (idx k) a u).1) =
        Fin.cons a.1 (fun k ↦ (u (idx' k)).1) ∘ s := by
      ext k; cases hk : idx k <;> simp [hk, s, idx']
    have hv : (fun k ↦ (Option.elim (idx k) b v).1) =
        Fin.cons b.1 (fun k ↦ (v (idx' k)).1) ∘ s := by
      ext k; cases hk : idx k <;> simp [hk, s, idx']
    rw [hu, hv, ← RatFormula.evalTracial_substNone U s, ← RatFormula.evalTracial_substNone V s]
    exact hab n idx' (φ.substNone s)
  · have hnone : ∀ k, idx k = none := fun k ↦ by
      cases hk : idx k with | none => rfl | some i => exact absurd ⟨i⟩ hι
    let s : Fin n → Fin 1 := fun _ ↦ 0
    have hu : (fun k ↦ (Option.elim (idx k) a u).1) =
        Fin.cons a.1 (fun k : Fin 0 ↦ (u (Fin.elim0 k)).1) ∘ s := by ext k; simp [hnone k, s]
    have hv : (fun k ↦ (Option.elim (idx k) b v).1) =
        Fin.cons b.1 (fun k : Fin 0 ↦ (v (Fin.elim0 k)).1) ∘ s := by ext k; simp [hnone k, s]
    rw [hu, hv, ← RatFormula.evalTracial_substNone U s, ← RatFormula.evalTracial_substNone V s]
    exact hab 0 Fin.elim0 (φ.substNone s)

private def ratFormulaFinSup : ∀ {n : ℕ} (k : ℕ), (Fin (k + 1) → RatFormula n) → RatFormula n
  | _, 0, f => f 0
  | _, k + 1, f => .max (ratFormulaFinSup k (fun i ↦ f i.castSucc)) (f (Fin.last (k + 1)))

private lemma ratFormulaFinSup_evalTracial_le_iff (U : Ultrafilter ℕ) {n : ℕ} :
    ∀ (k : ℕ) (f : Fin (k + 1) → RatFormula n) (ρ : Fin n → TracialMatrixUltraproduct U) (r : ℝ),
      (ratFormulaFinSup k f).toTracial.evalTracial U ρ ≤ r ↔
        ∀ i : Fin (k + 1), (f i).toTracial.evalTracial U ρ ≤ r
  | 0, _, _, _ => ⟨fun h i ↦ by rw [Fin.eq_zero i]; exact h, fun h ↦ h 0⟩
  | k + 1, f, ρ, r => by
    simp only [ratFormulaFinSup, RatFormula.toTracial, TracialMatrixFormula.evalTracial,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, max_le_iff]
    rw [ratFormulaFinSup_evalTracial_le_iff U k]
    exact ⟨fun ⟨h1, h2⟩ i ↦ Fin.lastCases h2 h1 i, fun h ↦ ⟨fun i ↦ h i.castSucc, h (Fin.last _)⟩⟩

private lemma ratFormulaFinSup_evalMatrix_lt_iff (m : ℕ) {n : ℕ} :
    ∀ (k : ℕ) (f : Fin (k + 1) → RatFormula n)
      (ρ : Fin n → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (r : ℝ),
      (ratFormulaFinSup k f).toTracial.evalMatrix m ρ < r ↔
        ∀ i : Fin (k + 1), (f i).toTracial.evalMatrix m ρ < r
  | 0, _, _, _ => ⟨fun h i ↦ by rw [Fin.eq_zero i]; exact h, fun h ↦ h 0⟩
  | k + 1, f, ρ, r => by
    simp only [ratFormulaFinSup, RatFormula.toTracial, TracialMatrixFormula.evalMatrix,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, max_lt_iff]
    rw [ratFormulaFinSup_evalMatrix_lt_iff m k]
    exact ⟨fun ⟨h1, h2⟩ i ↦ Fin.lastCases h2 h1 i, fun h ↦ ⟨fun i ↦ h i.castSucc, h (Fin.last _)⟩⟩

/-- **One-Step Countable Saturation** on the operator-norm unit ball of
`TracialMatrixUltraproduct`. -/
private theorem exists_extend_isPartialElem {U V : Ultrafilter ℕ}
    (hU : IsNonprincipal U) (hV : IsNonprincipal V) {ι : Type*} [Countable ι]
    {u : ι → {x : TracialMatrixUltraproduct U // ‖x‖ ≤ 1}}
    {v : ι → {y : TracialMatrixUltraproduct V // ‖y‖ ≤ 1}}
    (hpart : IsPartialElem U V u v) (a : {x : TracialMatrixUltraproduct U // ‖x‖ ≤ 1}) :
    ∃ b : {y : TracialMatrixUltraproduct V // ‖y‖ ≤ 1},
      IsPartialElem U V (fun o ↦ Option.elim o a u) (fun o ↦ Option.elim o b v) := by
  let _ := hU
  let Cond := Σ (n : ℕ) (k_eps : ℕ), (Fin n → ι) × RatFormula (n + 1)
  have : Nonempty Cond := ⟨⟨0, 0, Fin.elim0, .const 0⟩⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat Cond
  let r : ℕ → ℝ := fun j ↦
    (enum j).2.2.2.toTracial.evalTracial U (Fin.cons a.1 (fun k ↦ (u ((enum j).2.2.1 k)).1))
  obtain ⟨a_seq, _ha_op, _ha_mk⟩ := exists_seqMat_opNorm_le_one U a.2
  choose xU_seq _hxU_op _hxU_mk using fun i : ι ↦ exists_seqMat_opNorm_le_one U (u i).2
  choose xV_seq hxV_op hxV_mk using fun i : ι ↦ exists_seqMat_opNorm_le_one V (v i).2
  have hex_approx : ∀ N : ℕ, ∃ yN : MatrixSeqAlg, (∀ m, opNorm (seqMat yN m) ≤ 1) ∧
      ∀ j ≤ N, |(enum j).2.2.2.toTracial.evalTracial V
        (Fin.cons (tracialQuotMk V yN) (fun k ↦ (v ((enum j).2.2.1 k)).1)) - r j| ≤
        1 / ((N : ℝ) + 1) := by
    intro N; let δ : ℝ := 1 / (4 * ((N : ℝ) + 1))
    have hδ : 0 < δ := one_div_pos.mpr (mul_pos (by norm_num) (by exact_mod_cast Nat.succ_pos N))
    choose q hq using fun j : Fin (N + 1) ↦
      let ⟨q, hq1, hq2⟩ := exists_rat_btwn (sub_lt_self (r j.1) hδ)
      (⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩ : ∃ q : ℚ, |r j.1 - (q : ℝ)| < δ)
    let L : ℕ := ∑ j : Fin (N + 1), (enum j.1).1
    let offset : Fin (N + 1) → ℕ := fun j ↦
      ∑ i ∈ Finset.univ.filter (fun i : Fin (N + 1) ↦ i < j), (enum i.1).1
    have hoff_lt : ∀ (j : Fin (N + 1)) (k : Fin (enum j.1).1), offset j + k.1 < L := fun j k ↦ by
      have hj_mem : j ∈ Finset.univ.filter (fun i : Fin (N + 1) ↦ ¬ i < j) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, lt_irrefl j⟩
      have hle := Finset.single_le_sum (f := fun i : Fin (N + 1) ↦ (enum i.1).1)
        (fun _ _ ↦ Nat.zero_le _) hj_mem
      have hdecomp := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (N + 1)))
        (fun i ↦ i < j) (fun i ↦ (enum i.1).1)
      dsimp [L, offset]; omega
    classical
    let paramIdx : Fin L → ι := fun l ↦
      if h : ∃ p : Σ j : Fin (N + 1), Fin (enum j.1).1, offset p.1 + p.2.1 = l.1 then
        (enum h.choose.1.1).2.2.1 h.choose.2
      else
        have hpos : 0 < L := lt_of_le_of_lt (Nat.zero_le _) l.2
        have hex_j₀ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
        (enum (Classical.choose hex_j₀).1).2.2.1
          ⟨0, Nat.pos_of_ne_zero (Classical.choose_spec hex_j₀).2⟩
    have hparam_spec : ∀ (j : Fin (N + 1)) (k : Fin (enum j.1).1),
        paramIdx ⟨offset j + k.1, hoff_lt j k⟩ = (enum j.1).2.2.1 k := fun j k ↦ by
      have hex : ∃ p : Σ j' : Fin (N + 1), Fin (enum j'.1).1, offset p.1 + p.2.1 = offset j + k.1 :=
        ⟨⟨j, k⟩, rfl⟩
      simp only [paramIdx, hex, ↓reduceDIte]; have _heq := hex.choose_spec
      have hj_eq : hex.choose.1 = j := by
        by_contra hne
        have hmono : ∀ a b : Fin (N + 1), a < b → offset a + (enum a.1).1 ≤ offset b :=
          fun a b hab ↦ by
            dsimp [offset]
            have hnot : a ∉ Finset.univ.filter (fun i : Fin (N + 1) ↦ i < a) := by simp
            rw [add_comm, ← Finset.sum_insert (f := fun i : Fin (N + 1) ↦ (enum i.1).1) hnot]
            refine Finset.sum_le_sum_of_subset fun x hx ↦ ?_
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
            · exact Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hx').2 hab⟩
        rcases lt_trichotomy hex.choose.1 j with hlt | heq1 | hgt
        · have := hmono _ _ hlt; omega
        · exact hne heq1
        · have := hmono _ _ hgt; omega
      have hoff_eq : offset hex.choose.1 = offset j := congrArg offset hj_eq
      have hk_eq : hex.choose.2 = Fin.cast (by rw [hj_eq]) k := Fin.ext (by dsimp; omega)
      generalize hp : hex.choose = p at hj_eq hk_eq; rcases p with ⟨j', k'⟩
      dsimp only at hj_eq hk_eq; subst j'; dsimp only; rw [hk_eq]; rfl
    let shiftJ : (j : Fin (N + 1)) → Fin ((enum j.1).1 + 1) → Fin (L + 1) :=
      fun j i ↦ Fin.cases 0 (fun k ↦ (⟨offset j + k.1, hoff_lt j k⟩ : Fin L).succ) i
    let termJ : Fin (N + 1) → RatFormula (L + 1) :=
      fun j ↦ ((RatFormula.substNone (shiftJ j) (enum j.1).2.2.2).sub (RatFormula.const (q j))).abs
    let Φ_N : RatFormula L := (ratFormulaFinSup N termJ).sInf
    have hΦ_U : Φ_N.toTracial.evalTracial U (fun l ↦ (u (paramIdx l)).1) < δ := by
      dsimp only [Φ_N, RatFormula.toTracial]
      rw [TracialMatrixFormula.evalTracial_sInf]
      have hcons_eq : ∀ j : Fin (N + 1),
          Fin.cons a.1 (fun l ↦ (u (paramIdx l)).1) ∘ shiftJ j =
            Fin.cons a.1 (fun k ↦ (u ((enum j.1).2.2.1 k)).1) := fun j ↦ by
        ext i; refine Fin.cases rfl (fun k ↦ ?_) i; dsimp [shiftJ]
        exact congrArg (fun idx ↦ (u idx).1) (hparam_spec j k)
      have hle : (ratFormulaFinSup N termJ).toTracial.evalTracial U
          (Fin.cons a.1 (fun l ↦ (u (paramIdx l)).1)) ≤
          Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨0⟩)
            fun j : Fin (N + 1) ↦ |r j.1 - (q j : ℝ)| := by
        rw [ratFormulaFinSup_evalTracial_le_iff]; intro j
        simp only [termJ, RatFormula.toTracial, TracialMatrixFormula.evalTracial_connective,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          RatFormula.evalTracial_substNone, hcons_eq j]
        exact Finset.le_sup' (fun j' : Fin (N + 1) ↦ |r j'.1 - (q j' : ℝ)|) (Finset.mem_univ j)
      have hbdd : BddBelow ((fun w ↦ (ratFormulaFinSup N termJ).toTracial.evalTracial U
          (Fin.cons w fun l ↦ (u (paramIdx l)).1)) '' {w | ‖w‖ ≤ 1}) :=
        ⟨-(ratFormulaFinSup N termJ).toTracial.evalBound, by rintro _ ⟨w, hw, rfl⟩; exact (abs_le.mp
          ((ratFormulaFinSup N termJ).toTracial.abs_evalTracial_le_evalBound U
            (CStarFormula.norm_finCons_le (fun l ↦ (u (paramIdx l)).2) hw))).1⟩
      exact (csInf_le hbdd (Set.mem_image_of_mem _ a.2)).trans_lt
        (hle.trans_lt ((Finset.sup'_lt_iff _).mpr fun j _ ↦ hq j))
    have hΦ_V : Φ_N.toTracial.evalTracial V (fun l ↦ (v (paramIdx l)).1) < δ := by
      have heq := hpart L paramIdx Φ_N; rwa [← heq]
    have hlos_V := Φ_N.toTracial.tendsto_eval_tracialUltraproduct V
      (fun l ↦ xV_seq (paramIdx l)) (fun l m ↦ hxV_op (paramIdx l) m)
    have hV_rep : (fun l ↦ tracialQuotMk V (xV_seq (paramIdx l))) = fun l ↦ (v (paramIdx l)).1 :=
      funext fun l ↦ hxV_mk (paramIdx l)
    rw [hV_rep] at hlos_V
    let B_N : Set ℕ :=
      {m : ℕ | N ≤ m ∧ Φ_N.toTracial.evalMatrix m (fun l ↦ seqMat (xV_seq (paramIdx l)) m) < δ}
    have hBN_mem : B_N ∈ V := Filter.inter_mem
      (isNonprincipal_iff_le_cofinite.mp hV (Filter.mem_cofinite.mpr
        ((Set.finite_Iio N).subset fun m (hm : m ∈ {m | N ≤ m}ᶜ) ↦ Nat.lt_of_not_ge hm)))
      (hlos_V.eventually (Iio_mem_nhds hΦ_V))
    have hw_ex : ∀ m : ℕ, ∃ w : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ, opNorm w ≤ 1 ∧
        (m ∈ B_N → ∀ j : Fin (N + 1),
          |(enum j.1).2.2.2.toTracial.evalMatrix m
            (Fin.cons w (fun k ↦ seqMat (xV_seq ((enum j.1).2.2.1 k)) m)) -
            (q j : ℝ)| < 2 * δ) := by
      intro m; by_cases hm : m ∈ B_N
      · have hlt := hm.2
        dsimp only [Φ_N, RatFormula.toTracial] at hlt
        rw [TracialMatrixFormula.evalMatrix_sInf] at hlt
        obtain ⟨_, ⟨w, hw_op, rfl⟩, hw_lt⟩ := exists_lt_of_csInf_lt
          (Set.image_nonempty.mpr ⟨0, by
            rw [Set.mem_ofPred_eq, opNorm_def]; open scoped Matrix.Norms.L2Operator in simp⟩) hlt
        rw [ratFormulaFinSup_evalMatrix_lt_iff] at hw_lt; refine ⟨w, hw_op, fun _ j ↦ ?_⟩
        have hj_lt := hw_lt j
        simp only [termJ, RatFormula.toTracial, TracialMatrixFormula.evalMatrix_connective,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          RatFormula.evalMatrix_substNone] at hj_lt
        have hcons_m : Fin.cons w (fun l ↦ seqMat (xV_seq (paramIdx l)) m) ∘ shiftJ j =
            Fin.cons w (fun k ↦ seqMat (xV_seq ((enum j.1).2.2.1 k)) m) := by
          ext i; refine Fin.cases rfl (fun k ↦ ?_) i
          dsimp only [Function.comp_apply, shiftJ]
          simp only [Fin.cases_succ, Fin.cons_succ, hparam_spec j k]
        rw [hcons_m] at hj_lt; linarith
      · exact ⟨0, by rw [opNorm_def]; open scoped Matrix.Norms.L2Operator in simp,
          fun h ↦ absurd h hm⟩
    choose w hw_op hw_spec using hw_ex
    let yN : MatrixSeqAlg := ofSeqMat w ⟨1, hw_op⟩
    refine ⟨yN, fun m ↦ by rw [seqMat_ofSeqMat]; exact hw_op m, fun j hj ↦ ?_⟩
    let jFin : Fin (N + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    let seqTuple : Fin ((enum j).1 + 1) → MatrixSeqAlg :=
      Fin.cons yN (fun k ↦ xV_seq ((enum j).2.2.1 k))
    have hlos_j := (enum j).2.2.2.toTracial.tendsto_eval_tracialUltraproduct V seqTuple
      (fun k m ↦ Fin.cases
        (by dsimp [seqTuple]; rw [Fin.cons_zero, seqMat_ofSeqMat]; exact hw_op m)
        (fun k' ↦ hxV_op _ m) k)
    have htuple_mk : (fun k ↦ tracialQuotMk V (seqTuple k)) =
        Fin.cons (tracialQuotMk V yN) (fun k ↦ (v ((enum j).2.2.1 k)).1) :=
      funext fun k ↦ Fin.cases rfl (fun k' ↦ hxV_mk _) k
    rw [htuple_mk] at hlos_j
    refine isClosed_Iic.mem_of_tendsto
      ((continuous_abs.tendsto _).comp (hlos_j.sub tendsto_const_nhds)) ?_
    filter_upwards [hBN_mem] with m hmB
    have h1 := hw_spec m hmB jFin; have h2 := hq jFin
    have hcoord : (fun k ↦ seqMat (seqTuple k) m) =
        Fin.cons (w m) (fun k ↦ seqMat (xV_seq ((enum j).2.2.1 k)) m) :=
      funext fun k ↦ Fin.cases (by simp [seqTuple, yN]) (fun _ ↦ rfl) k
    dsimp only [Function.comp_apply]; rw [hcoord]
    have htri : |(enum j).2.2.2.toTracial.evalMatrix m
          (Fin.cons (w m) (fun k ↦ seqMat (xV_seq ((enum j).2.2.1 k)) m)) - r j| ≤
        |(enum j).2.2.2.toTracial.evalMatrix m
          (Fin.cons (w m) (fun k ↦ seqMat (xV_seq ((enum j).2.2.1 k)) m)) - (q jFin : ℝ)| +
        |r j - (q jFin : ℝ)| := by
      rw [show (enum j).2.2.2.toTracial.evalMatrix m
          (Fin.cons (w m) (fun k ↦ seqMat (xV_seq ((enum j).2.2.1 k)) m)) - r j =
        ((enum j).2.2.2.toTracial.evalMatrix m
          (Fin.cons (w m) (fun k ↦ seqMat (xV_seq ((enum j).2.2.1 k)) m)) - (q jFin : ℝ)) -
        (r j - (q jFin : ℝ)) by ring]; exact abs_sub _ _
    have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by exact_mod_cast Nat.succ_pos N
    have h3δ : 3 * δ ≤ 1 / ((N : ℝ) + 1) := by
      dsimp [δ]; rw [mul_one_div, div_le_div_iff₀ (mul_pos (by norm_num) hNpos) hNpos]; nlinarith
    exact htri.trans ((add_lt_add h1 h2).le.trans (by linarith))
  choose yN hyN_op hyN_spec using hex_approx
  let M : ℕ → ℕ := fun N ↦ N + (Finset.range (N + 1)).sup (fun j ↦ (enum j).2.1)
  let D : ℕ → Set ℕ := fun N ↦ {m : ℕ | N ≤ m ∧ ∀ j ≤ N,
    |(enum j).2.2.2.toTracial.evalMatrix m
      (Fin.cons (seqMat (yN (M N)) m) (fun k ↦ seqMat (xV_seq ((enum j).2.2.1 k)) m)) - r j| <
      2 / (((enum j).2.1 : ℝ) + 1)}
  have hD_mem : ∀ N : ℕ, D N ∈ V := fun N ↦ by
    have hge := isNonprincipal_iff_le_cofinite.mp hV (Filter.mem_cofinite.mpr
      ((Set.finite_Iio N).subset fun m (hm : m ∈ {m | N ≤ m}ᶜ) ↦ Nat.lt_of_not_ge hm))
    have hbi := (Filter.biInter_finset_mem (Finset.range (N + 1))).mpr fun j hj ↦ by
      have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      let seqTuple : Fin ((enum j).1 + 1) → MatrixSeqAlg :=
        Fin.cons (yN (M N)) (fun k ↦ xV_seq ((enum j).2.2.1 k))
      have hlos_j := (enum j).2.2.2.toTracial.tendsto_eval_tracialUltraproduct V seqTuple
        (fun k m ↦ Fin.cases (hyN_op (M N) m) (fun _ ↦ hxV_op _ m) k)
      have htuple_mk : (fun k ↦ tracialQuotMk V (seqTuple k)) =
          Fin.cons (tracialQuotMk V (yN (M N))) (fun k ↦ (v ((enum j).2.2.1 k)).1) :=
        funext fun k ↦ Fin.cases rfl (fun _ ↦ hxV_mk _) k
      rw [htuple_mk] at hlos_j
      have hcoord : ∀ m, (enum j).2.2.2.toTracial.evalMatrix m
            (Fin.cons (seqMat (yN (M N)) m) (fun k ↦ seqMat (xV_seq ((enum j).2.2.1 k)) m)) =
          (enum j).2.2.2.toTracial.evalMatrix m (fun k ↦ seqMat (seqTuple k) m) := fun m ↦ by
        congr 1; ext k; exact Fin.cases rfl (fun _ ↦ rfl) k
      have hk_pos : (0 : ℝ) < ((enum j).2.1 : ℝ) + 1 := by exact_mod_cast Nat.succ_pos _
      have hkeps_le : (enum j).2.1 ≤ M N :=
        le_trans (Finset.le_sup (f := fun j' ↦ (enum j').2.1) hj) (Nat.le_add_left _ N)
      have h1 := hyN_spec (M N) j (le_trans hjN (Nat.le_add_right N _))
      have h2 : (1 : ℝ) / ((M N : ℝ) + 1) ≤ 1 / (((enum j).2.1 : ℝ) + 1) :=
        one_div_le_one_div_of_le hk_pos (by exact_mod_cast Nat.add_le_add_right hkeps_le 1)
      have h3 : (0 : ℝ) < 1 / (((enum j).2.1 : ℝ) + 1) := one_div_pos.mpr hk_pos
      have h2x : 2 / (((enum j).2.1 : ℝ) + 1) =
          1 / (((enum j).2.1 : ℝ) + 1) + 1 / (((enum j).2.1 : ℝ) + 1) := by ring
      have hev : ∀ᶠ m in (V : Filter ℕ),
          |(enum j).2.2.2.toTracial.evalMatrix m
            (Fin.cons (seqMat (yN (M N)) m) (fun k ↦ seqMat (xV_seq ((enum j).2.2.1 k)) m)) -
          r j| < 2 / (((enum j).2.1 : ℝ) + 1) := by
        filter_upwards [((continuous_abs.tendsto _).comp
          (hlos_j.sub tendsto_const_nhds)).eventually (Iio_mem_nhds (by linarith))] with m hm
        dsimp only [Function.comp_apply] at hm; simpa only [hcoord] using hm
      exact hev
    exact Filter.mem_of_superset (Filter.inter_mem hge hbi) fun m ⟨hmN, hm⟩ ↦
      ⟨hmN, fun j hjN ↦ Set.mem_iInter₂.mp hm j (Finset.mem_range.mpr (Nat.lt_succ_of_le hjN))⟩
  let D' : ℕ → Set ℕ := fun N ↦ if N = 0 then Set.univ else D N
  have hD'_mem : ∀ N : ℕ, D' N ∈ V := fun N ↦ by
    dsimp [D']; split_ifs
    · exact Filter.univ_mem
    · exact hD_mem N
  classical
  let Nof : ℕ → ℕ := fun m ↦ (Finset.range (m + 1)).sup (fun N ↦ if m ∈ D' N then N else 0)
  have hNof_mem : ∀ m : ℕ, m ∈ D' (Nof m) := fun m ↦ by
    by_cases h0 : Nof m = 0
    · simp [h0, D']
    · obtain ⟨N, _, hN_eq⟩ := Finset.exists_mem_eq_sup (Finset.range (m + 1))
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩ (fun N ↦ if m ∈ D' N then N else 0)
      change Nof m = if m ∈ D' N then N else 0 at hN_eq
      split_ifs at hN_eq with hmD
      · rw [hN_eq]; exact hmD
      · exact absurd hN_eq h0
  let yInf : MatrixSeqAlg := ofSeqMat (fun m ↦ seqMat (yN (M (Nof m))) m)
    ⟨1, fun m ↦ hyN_op (M (Nof m)) m⟩
  have hyInf_op : ∀ m, opNorm (seqMat yInf m) ≤ 1 := fun m ↦ by
    rw [seqMat_ofSeqMat]; exact hyN_op (M (Nof m)) m
  let b : {y : TracialMatrixUltraproduct V // ‖y‖ ≤ 1} := ⟨tracialQuotMk V yInf, by
    rw [tracialQuotMk_apply]
    exact (TwoSidedIdeal.Quotient.norm_mk_le (tracialVanishingIdeal V) _).trans
      (CStarLpProduct.norm_le_of_forall_le zero_le_one fun m ↦ by
        rw [norm_apply_eq_opNorm_seqMat]; exact hyInf_op m)⟩
  refine ⟨b, isPartialElem_option fun n idx ψ ↦ eq_of_forall_dist_le fun ε hε ↦ ?_⟩
  obtain ⟨k_eps, hk_eps⟩ := exists_nat_gt ((2 : ℝ) / ε)
  obtain ⟨j, hj_eq⟩ := henum ⟨n, k_eps, idx, ψ⟩
  let N₀ : ℕ := j + 1
  let seqTuple : Fin (n + 1) → MatrixSeqAlg := Fin.cons yInf (fun k ↦ xV_seq (idx k))
  have hlos_ψ := ψ.toTracial.tendsto_eval_tracialUltraproduct V seqTuple
    (fun k m ↦ Fin.cases (hyInf_op m) (fun _ ↦ hxV_op _ m) k)
  have htuple_mk : (fun k ↦ tracialQuotMk V (seqTuple k)) =
      Fin.cons b.1 (fun k ↦ (v (idx k)).1) := funext fun k ↦ Fin.cases rfl (fun _ ↦ hxV_mk _) k
  rw [htuple_mk] at hlos_ψ
  have hr_eq : r j = ψ.toTracial.evalTracial U (Fin.cons a.1 (fun k ↦ (u (idx k)).1)) := by
    dsimp [r]; rw [hj_eq]
  rw [Real.dist_eq, abs_sub_comm, ← hr_eq]
  have hbound_k : |ψ.toTracial.evalTracial V (Fin.cons b.1 (fun k ↦ (v (idx k)).1)) - r j| ≤
      2 / ((k_eps : ℝ) + 1) := by
    refine isClosed_Iic.mem_of_tendsto
      ((continuous_abs.tendsto _).comp (hlos_ψ.sub tendsto_const_nhds)) ?_
    filter_upwards [hD'_mem N₀] with m hmD'
    have hmD : m ∈ D N₀ := by simpa [D', Nat.succ_ne_zero j] using hmD'
    have hNof_ge₀ : N₀ ≤ Nof m := by
      simpa [hmD'] using (Finset.le_sup (f := fun N' ↦ if m ∈ D' N' then N' else 0)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hmD.1)))
    have hNof_ne : Nof m ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (Nat.succ_pos j) hNof_ge₀)
    have hmD_Nof : m ∈ D (Nof m) := by have hm' := hNof_mem m; simpa [D', hNof_ne] using hm'
    have hstep := hmD_Nof.2 j (le_trans (Nat.le_succ j) hNof_ge₀)
    have hcoord : (fun k ↦ seqMat (seqTuple k) m) =
        Fin.cons (seqMat (yN (M (Nof m))) m) (fun k ↦ seqMat (xV_seq (idx k)) m) :=
      funext fun k ↦ Fin.cases (by simp [seqTuple, yInf]) (fun _ ↦ rfl) k
    dsimp only [Function.comp_apply]
    rw [hcoord]; generalize enum j = c at hstep hj_eq; subst hj_eq; exact hstep.le
  have hk_pos : (0 : ℝ) < (k_eps : ℝ) + 1 := by exact_mod_cast Nat.succ_pos k_eps
  have hlt : 2 / ((k_eps : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ hk_pos]; have := (div_lt_iff₀ hε).mp hk_eps; nlinarith
  exact hbound_k.trans hlt.le

private lemma mk_tracialUnitBall_eq_aleph_one (hCH : Cardinal.ContinuumHypothesis)
    (U : Ultrafilter ℕ) :
    Cardinal.mk {x : TracialMatrixUltraproduct U // ‖x‖ ≤ 1} = Cardinal.aleph 1 := by
  rw [← Cardinal.continuumHypothesis_iff.mp hCH]; refine le_antisymm ?_ ?_
  · classical
    let qMap : (∀ m : ℕ, Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) → TracialMatrixUltraproduct U :=
      fun f ↦ if hf : ∃ C : ℝ, ∀ m : ℕ, opNorm (f m) ≤ C then tracialQuotMk U (ofSeqMat f hf) else 0
    have hsurj : Function.Surjective qMap := fun x ↦ by
      obtain ⟨a, rfl⟩ := tracialQuotMk_surjective U x; refine ⟨fun m ↦ seqMat a m, ?_⟩
      have hf : ∃ C : ℝ, ∀ m : ℕ, opNorm (seqMat a m) ≤ C := ⟨‖a‖, opNorm_seqMat_le_norm a⟩
      dsimp only [qMap]; split_ifs; exact congrArg (tracialQuotMk U) (by ext m i j; rfl)
    have hmk_mat : ∀ m : ℕ,
        Cardinal.mk (Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) = Cardinal.continuum.{0} := fun m ↦ by
      have heq : Cardinal.mk (Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) =
          Cardinal.mk ℂ ^ ((m + 1) * (m + 1)) := by
        simp only [Matrix, Cardinal.mk_pi, Cardinal.prod_const, Cardinal.mk_fintype,
          Fintype.card_fin, Cardinal.lift_uzero, Cardinal.power_natCast, ← pow_mul]
      rw [heq, Cardinal.mk_complex]
      exact Cardinal.power_nat_eq Cardinal.aleph0_le_continuum
        (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.succ_ne_zero m) (Nat.succ_ne_zero m)))
    have hprod : Cardinal.mk (∀ m : ℕ, Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) =
        Cardinal.continuum.{0} := by
      rw [Cardinal.mk_pi]; simp_rw [hmk_mat]; rw [Cardinal.prod_const, Cardinal.mk_denumerable]
      simp [Cardinal.continuum_power_aleph0]
    exact (Cardinal.mk_subtype_le _).trans ((Cardinal.mk_le_of_surjective hsurj).trans_eq hprod)
  · rw [← Cardinal.mk_complex]
    let emb : ℂ → {x : TracialMatrixUltraproduct U // ‖x‖ ≤ 1} := fun z ↦
      let w : ℂ := ((1 + ‖z‖)⁻¹ : ℝ) * z
      ⟨algebraMap ℂ (TracialMatrixUltraproduct U) w, by
        rw [Algebra.algebraMap_eq_smul_one, norm_smul]
        have hpos : 0 < 1 + ‖z‖ := by linarith [norm_nonneg z]
        have hw : ‖w‖ ≤ 1 := by
          dsimp [w]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
          exact inv_mul_le_one_of_le₀ (by linarith [norm_nonneg z]) hpos.le
        have h1 : ‖(1 : TracialMatrixUltraproduct U)‖ ≤ 1 := by
          rw [← map_one (tracialQuotMk U), tracialQuotMk_apply]
          exact (TwoSidedIdeal.Quotient.norm_mk_le (tracialVanishingIdeal U) 1).trans
            (CStarLpProduct.norm_le_of_forall_le zero_le_one fun m ↦ by
              rw [norm_apply_eq_opNorm_seqMat, seqMat_one]; exact (opNorm_one (Nat.succ_pos m)).le)
        exact (mul_le_of_le_one_right (norm_nonneg _) h1).trans hw⟩
    refine Cardinal.mk_le_of_injective (f := emb) fun z₁ z₂ h ↦ ?_
    have htr := congrArg (tracialUltraproductTrace U) (congrArg Subtype.val h)
    dsimp only [emb] at htr
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul, map_smul,
      (isTracialState_tracialUltraproductTrace U).map_one, smul_eq_mul, mul_one,
      smul_eq_mul, mul_one] at htr
    have hp1 : 0 < 1 + ‖z₁‖ := by linarith [norm_nonneg z₁]
    have hp2 : 0 < 1 + ‖z₂‖ := by linarith [norm_nonneg z₂]
    have hnorm : ‖z₁‖ = ‖z₂‖ := by
      have hn := congrArg norm htr
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hp1.le),
        Real.norm_of_nonneg (inv_nonneg.mpr hp2.le)] at hn
      have hcross : ‖z₁‖ * (1 + ‖z₂‖) = ‖z₂‖ * (1 + ‖z₁‖) := by
        calc ‖z₁‖ * (1 + ‖z₂‖) = ((1 + ‖z₁‖)⁻¹ * ‖z₁‖) * (1 + ‖z₁‖) * (1 + ‖z₂‖) := by
              rw [mul_right_comm _ ‖z₁‖, inv_mul_cancel₀ hp1.ne', one_mul]
          _ = ((1 + ‖z₂‖)⁻¹ * ‖z₂‖) * (1 + ‖z₂‖) * (1 + ‖z₁‖) := by rw [hn]; ring
          _ = ‖z₂‖ * (1 + ‖z₁‖) := by
              rw [mul_right_comm _ ‖z₂‖, inv_mul_cancel₀ hp2.ne', one_mul]
      linarith
    rw [hnorm] at htr
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (inv_ne_zero hp2.ne')) htr

/-- **Transfinite Back-and-Forth under CH**: if `U, V` are nonprincipal ultrafilters with
`TracialElemEquiv U V`, then under `Cardinal.ContinuumHypothesis` there exists a partial elementary
bijection between the closed operator-norm unit balls of `TracialMatrixUltraproduct U` and
`TracialMatrixUltraproduct V`. -/
private theorem exists_unitBallEquiv_isPartialElem (hCH : Cardinal.ContinuumHypothesis)
    {U V : Ultrafilter ℕ} (hU : IsNonprincipal U) (hV : IsNonprincipal V)
    (hequiv : TracialElemEquiv U V) :
    ∃ Φ₀ : {x : TracialMatrixUltraproduct U // ‖x‖ ≤ 1} ≃
        {y : TracialMatrixUltraproduct V // ‖y‖ ≤ 1},
      IsPartialElem U V (fun x ↦ x) Φ₀ := by
  let BU := {x : TracialMatrixUltraproduct U // ‖x‖ ≤ 1}
  let BV := {y : TracialMatrixUltraproduct V // ‖y‖ ≤ 1}
  let Ω := Set.Iio (Ordinal.omega 1 : Ordinal.{0})
  have hmkΩ : Cardinal.mk Ω = Cardinal.lift.{1, 0} (Cardinal.aleph.{0} 1) := by
    rw [Ordinal.cardinalMk_Iio, Ordinal.card_omega]
  obtain ⟨enumU⟩ := Cardinal.lift_mk_eq'.mp (by
    rw [Cardinal.lift_uzero, hmkΩ, mk_tracialUnitBall_eq_aleph_one hCH U] :
    Cardinal.lift.{0, 1} (Cardinal.mk Ω) = Cardinal.lift.{1, 0} (Cardinal.mk BU))
  obtain ⟨enumV⟩ := Cardinal.lift_mk_eq'.mp (by
    rw [Cardinal.lift_uzero, hmkΩ, mk_tracialUnitBall_eq_aleph_one hCH V] :
    Cardinal.lift.{0, 1} (Cardinal.mk Ω) = Cardinal.lift.{1, 0} (Cardinal.mk BV))
  let Idx := Ω × Bool
  let rBool : Bool → Bool → Prop := fun b₁ b₂ ↦ b₁ = false ∧ b₂ = true
  let r : Idx → Idx → Prop := Prod.Lex (· < ·) rBool
  have hr_trans : ∀ {x y z : Idx}, r x y → r y z → r x z := fun hxy hyz ↦ by
    cases hxy with
    | left b₁ b₂ h1 => cases hyz with
      | left _ b₃ h2 => exact Prod.Lex.left b₁ b₃ (lt_trans h1 h2)
      | right _ _ => exact Prod.Lex.left b₁ _ h1
    | right _ h1 => cases hyz with
      | left _ b₃ h2 => exact Prod.Lex.left _ b₃ h2
      | right _ h2 =>
        change _ = false ∧ _ = true at h1 h2; exact absurd (h1.2.symm.trans h2.1) Bool.noConfusion
  have hwf_bool : WellFounded rBool := ⟨fun b ↦ by
    cases b
    · exact Acc.intro false fun y hy ↦ by change y = false ∧ false = true at hy; cases hy.2
    · exact Acc.intro true fun y hy ↦ by
        change y = false ∧ true = true at hy; rcases hy with ⟨rfl, _⟩
        exact Acc.intro false fun z hz ↦ by change z = false ∧ false = true at hz; cases hz.2⟩
  have hwf : WellFounded r := WellFounded.prod_lex (InvImage.wf Subtype.val wellFounded_lt) hwf_bool
  have hcnt_prev : ∀ p : Idx, Countable {q : Idx // r q p} := fun ⟨α, b⟩ ↦ by
    have hcnt_α : Countable {β : Ω // β < α} := by
      rw [← Cardinal.mk_le_aleph0_iff]
      have hlt : α.1.card < Cardinal.aleph 1 := by
        rw [← Cardinal.lt_ord, Cardinal.ord_aleph]; exact α.2
      rw [← Cardinal.succ_aleph0] at hlt
      calc Cardinal.mk {β : Ω // β < α}
          ≤ Cardinal.mk (Set.Iio α.1) := Cardinal.mk_le_of_injective
            (f := fun β ↦ ⟨β.1.1, β.2⟩) fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h))
        _ = Cardinal.lift.{1, 0} α.1.card := Ordinal.cardinalMk_Iio α.1
        _ ≤ Cardinal.lift.{1, 0} Cardinal.aleph0 := Cardinal.lift_le.mpr (Order.lt_succ_iff.mp hlt)
        _ = Cardinal.aleph0.{1} := Cardinal.lift_aleph0
    let f : {q : Idx // r q ⟨α, b⟩} → ({β : Ω // β < α} × Bool) ⊕ Unit := fun q ↦
      if h : q.1.1 < α then Sum.inl (⟨q.1.1, h⟩, q.1.2) else Sum.inr ()
    refine Function.Injective.countable (f := f) fun ⟨⟨β₁, c₁⟩, hq₁⟩ ⟨⟨β₂, c₂⟩, hq₂⟩ h ↦ ?_
    dsimp only [f] at h; split_ifs at h with h1 h2 h2
    · injection h with hp; injection hp with hβ hc
      obtain rfl : β₁ = β₂ := congrArg Subtype.val hβ; subst hc; rfl
    · cases hq₁ with
      | left _ _ hlt₁ => exact absurd hlt₁ h1
      | right _ hrel₁ => cases hq₂ with
        | left _ _ hlt₂ => exact absurd hlt₂ h2
        | right _ hrel₂ => rcases hrel₁ with ⟨rfl, _⟩; rcases hrel₂ with ⟨rfl, _⟩; rfl
  classical
  let bf : Idx → BU × BV := WellFounded.fix hwf fun p ih ↦
    let u_prev : {q : Idx // r q p} → BU := fun q ↦ (ih q.1 q.2).1
    let v_prev : {q : Idx // r q p} → BV := fun q ↦ (ih q.1 q.2).2
    if hpart : IsPartialElem U V u_prev v_prev then
      match p with
      | ⟨α, false⟩ => (enumU α, (exists_extend_isPartialElem hU hV hpart (enumU α)).choose)
      | ⟨α, true⟩ =>
        ((exists_extend_isPartialElem hV hU (fun n idx φ ↦ (hpart n idx φ).symm) (enumV α)).choose,
          enumV α)
    else
      (⟨0, (norm_zero (E := TracialMatrixUltraproduct U)).trans_le zero_le_one⟩,
       ⟨0, (norm_zero (E := TracialMatrixUltraproduct V)).trans_le zero_le_one⟩)
  have hbf_part : ∀ p : Idx,
      IsPartialElem U V (fun q : {q : Idx // r q p} ↦ (bf q.1).1)
        (fun q : {q : Idx // r q p} ↦ (bf q.1).2) := by
    intro p; induction p using hwf.induction with
    | h p ih =>
      intro n idx φ; rcases eq_or_ne n 0 with rfl | hn
      · have h1 : (fun k : Fin 0 ↦ ((bf (idx k).1).1).1) = Fin.elim0 := funext fun k ↦ k.elim0
        have h2 : (fun k : Fin 0 ↦ ((bf (idx k).1).2).1) = Fin.elim0 := funext fun k ↦ k.elim0
        dsimp only; rw [h1, h2]; exact hequiv φ.toTracial
      · have h_le : ∀ i j : Fin n, r (idx i).1 (idx j).1 ∨ (idx i).1 = (idx j).1 ∨
            r (idx j).1 (idx i).1 := fun i j ↦ by
          rcases lt_trichotomy (idx i).1.1 (idx j).1.1 with hlt | hα | hgt
          · exact Or.inl (Prod.Lex.left _ _ hlt)
          · cases hi_b : (idx i).1.2 <;> cases hj_b : (idx j).1.2
            · exact Or.inr (Or.inl (Prod.ext hα (hi_b.trans hj_b.symm)))
            · refine Or.inl ?_
              rw [show (idx i).1 = ((idx i).1.1, false) from Prod.ext rfl hi_b,
                show (idx j).1 = ((idx i).1.1, true) from Prod.ext hα.symm hj_b]
              exact Prod.Lex.right _ ⟨rfl, rfl⟩
            · refine Or.inr (Or.inr ?_)
              rw [show (idx i).1 = ((idx i).1.1, true) from Prod.ext rfl hi_b,
                show (idx j).1 = ((idx i).1.1, false) from Prod.ext hα.symm hj_b]
              exact Prod.Lex.right _ ⟨rfl, rfl⟩
            · exact Or.inr (Or.inl (Prod.ext hα (hi_b.trans hj_b.symm)))
          · exact Or.inr (Or.inr (Prod.Lex.left _ _ hgt))
        have hex_max : ∀ (m : ℕ) (_hm : m ≠ 0) (idx' : Fin m → {q : Idx // r q p}),
            (∀ i j : Fin m, r (idx' i).1 (idx' j).1 ∨ (idx' i).1 = (idx' j).1 ∨
              r (idx' j).1 (idx' i).1) →
            ∃ k₀ : Fin m, ∀ k : Fin m, r (idx' k).1 (idx' k₀).1 ∨ (idx' k).1 = (idx' k₀).1 := by
          intro m; induction m with
          | zero => intro hm; exact absurd rfl hm
          | succ m ihm =>
            intro _ idx' h_le'; rcases eq_or_ne m 0 with rfl | hm
            · exact ⟨0, fun k ↦ Or.inr (congrArg (fun j : Fin 1 ↦ (idx' j).1) (Fin.eq_zero k))⟩
            · obtain ⟨k₁, hk₁⟩ :=
                ihm hm (fun k ↦ idx' k.castSucc) (fun i j ↦ h_le' i.castSucc j.castSucc)
              rcases h_le' k₁.castSucc (Fin.last m) with hlt | heq | hgt
              · refine ⟨Fin.last m, fun k ↦ Fin.lastCases (Or.inr rfl) (fun k' ↦ ?_) k⟩
                rcases hk₁ k' with h1 | h2
                · exact Or.inl (hr_trans h1 hlt)
                · exact Or.inl (h2 ▸ hlt)
              · refine ⟨Fin.last m, fun k ↦ Fin.lastCases (Or.inr rfl) (fun k' ↦ ?_) k⟩
                rcases hk₁ k' with h1 | h2
                · exact Or.inl (heq ▸ h1)
                · exact Or.inr (h2.trans heq)
              · exact ⟨k₁.castSucc, fun k ↦ Fin.lastCases (Or.inl hgt) (fun k' ↦ hk₁ k') k⟩
        obtain ⟨k₀, hk₀⟩ := hex_max n hn idx h_le
        let q₀ := (idx k₀).1; have ih_q₀ := ih q₀ (idx k₀).2
        generalize hq₀_eq : q₀ = p₀ at ih_q₀ hk₀; rcases p₀ with ⟨α, b⟩
        have hopt : IsPartialElem U V
            (fun o ↦ Option.elim o (bf (α, b)).1 (fun q : {q : Idx // r q (α, b)} ↦ (bf q.1).1))
            (fun o ↦
              Option.elim o (bf (α, b)).2 (fun q : {q : Idx // r q (α, b)} ↦ (bf q.1).2)) := by
          cases b
          · have hval : bf (α, false) =
                (enumU α, (exists_extend_isPartialElem hU hV ih_q₀ (enumU α)).choose) := by
              dsimp only [bf]; rw [WellFounded.fix_eq]; dsimp only
              split_ifs with h
              · rfl
              · exact absurd ih_q₀ h
            rw [hval]; exact (exists_extend_isPartialElem hU hV ih_q₀ (enumU α)).choose_spec
          · have ih_symm : IsPartialElem V U (fun q : {q : Idx // r q (α, true)} ↦ (bf q.1).2)
                (fun q : {q : Idx // r q (α, true)} ↦ (bf q.1).1) :=
              fun n' idx' φ' ↦ (ih_q₀ n' idx' φ').symm
            have hval : bf (α, true) =
                ((exists_extend_isPartialElem hV hU ih_symm (enumV α)).choose, enumV α) := by
              dsimp only [bf]; rw [WellFounded.fix_eq]; dsimp only
              split_ifs with h
              · rfl
              · exact absurd ih_q₀ h
            rw [hval]
            have hsymm := (exists_extend_isPartialElem hV hU ih_symm (enumV α)).choose_spec
            exact fun n' idx' φ' ↦ (hsymm n' idx' φ').symm
        let liftIdx : Fin n → Option {q : Idx // r q (α, b)} := fun k ↦
          if h : r (idx k).1 (α, b) then some ⟨(idx k).1, h⟩ else none
        have hk₀' : ∀ k : Fin n, r (idx k).1 (α, b) ∨ (idx k).1 = (α, b) := fun k ↦ by
          simpa [q₀, hq₀_eq] using hk₀ k
        have hu_lift : (fun k ↦ ((bf (idx k).1).1).1) = fun k ↦
            (Option.elim (liftIdx k) (bf (α, b)).1
              (fun q : {q : Idx // r q (α, b)} ↦ (bf q.1).1)).1 := by
          ext k; dsimp [liftIdx]; split_ifs with h
          · rfl
          · rw [(hk₀' k).resolve_left h]; rfl
        have hv_lift : (fun k ↦ ((bf (idx k).1).2).1) = fun k ↦
            (Option.elim (liftIdx k) (bf (α, b)).2
              (fun q : {q : Idx // r q (α, b)} ↦ (bf q.1).2)).1 := by
          ext k; dsimp [liftIdx]; split_ifs with h
          · rfl
          · rw [(hk₀' k).resolve_left h]; rfl
        rw [hu_lift, hv_lift]; exact hopt n liftIdx φ
  have hbf_all : IsPartialElem U V (fun p : Idx ↦ (bf p).1) (fun p : Idx ↦ (bf p).2) := by
    intro n idx φ; rcases eq_or_ne n 0 with rfl | hn
    · have h1 : (fun k : Fin 0 ↦ ((bf (idx k)).1).1) = Fin.elim0 := funext fun k ↦ k.elim0
      have h2 : (fun k : Fin 0 ↦ ((bf (idx k)).2).1) = Fin.elim0 := funext fun k ↦ k.elim0
      dsimp only; rw [h1, h2]; exact hequiv φ.toTracial
    · let γ : Ordinal.{0} := Finset.univ.sup'
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩) (fun k : Fin n ↦ (idx k).1.1)
      have hα_lt : γ + 1 < Ordinal.omega 1 := by
        have hlt1 : γ < Ordinal.omega 1 := (Finset.sup'_lt_iff _).mpr fun k _ ↦ (idx k).1.2
        rw [← Cardinal.ord_aleph, Cardinal.lt_ord] at hlt1 ⊢
        exact (by simp : (γ + 1).card ≤ γ.card + 1).trans_lt
          (Cardinal.add_lt_of_lt (Cardinal.aleph0_le_aleph 1) hlt1
            (Cardinal.one_lt_aleph0.trans Cardinal.aleph0_lt_aleph_one))
      exact hbf_part ⟨⟨γ + 1, hα_lt⟩, false⟩ n (fun k ↦ ⟨idx k, Prod.Lex.left _ _
        (Subtype.mk_lt_mk.mpr (lt_of_le_of_lt
          (Finset.le_sup' (fun k' : Fin n ↦ (idx k').1.1) (Finset.mem_univ k))
          ((Order.succ_eq_add_one γ) ▸ Order.lt_succ γ)))⟩) φ
  have hsurjU : ∀ x : BU, ∃ p : Idx, (bf p).1 = x := fun x ↦ by
    refine ⟨⟨enumU.symm x, false⟩, ?_⟩
    dsimp only [bf]; rw [WellFounded.fix_eq]; dsimp only
    split_ifs with h
    · exact enumU.apply_symm_apply x
    · exact absurd (hbf_part _) h
  have hsurjV : ∀ y : BV, ∃ p : Idx, (bf p).2 = y := fun y ↦ by
    refine ⟨⟨enumV.symm y, true⟩, ?_⟩
    dsimp only [bf]; rw [WellFounded.fix_eq]; dsimp only
    split_ifs with h
    · exact enumV.apply_symm_apply y
    · exact absurd (hbf_part _) h
  have heq_iff : ∀ p q : Idx, (bf p).1 = (bf q).1 ↔ (bf p).2 = (bf q).2 := fun p q ↦ by
    have hdiff := hbf_all 2 ![p, q] (.hsNorm (.add (.var 0) (.neg (.var 1))))
    dsimp [RatFormula.toTracial, RatTerm.toCStarTerm] at hdiff
    rw [← sub_eq_add_neg, ← sub_eq_add_neg] at hdiff
    have h0U : tracialL2NormCStar (tracialUltraproductTrace U) 0 = 0 := tracialL2NormCStar_zero _
    have h0V : tracialL2NormCStar (tracialUltraproductTrace V) 0 = 0 := tracialL2NormCStar_zero _
    exact ⟨fun hpq ↦ Subtype.ext (sub_eq_zero.mp (eq_zero_of_tracialL2NormCStar_eq_zero
        (by rw [hpq, sub_self, h0U] at hdiff; exact hdiff.symm))),
      fun hpq ↦ Subtype.ext (sub_eq_zero.mp (eq_zero_of_tracialL2NormCStar_eq_zero
        (by rw [hpq, sub_self, h0V] at hdiff; exact hdiff)))⟩
  let Φ₀ : BU ≃ BV :=
    { toFun := fun x ↦ (bf (hsurjU x).choose).2
      invFun := fun y ↦ (bf (hsurjV y).choose).1
      left_inv := fun x ↦ ((heq_iff _ _).mpr (hsurjV _).choose_spec).trans (hsurjU x).choose_spec
      right_inv := fun y ↦ ((heq_iff _ _).mp (hsurjU _).choose_spec).trans (hsurjV y).choose_spec }
  refine ⟨Φ₀, fun n idx φ ↦ ?_⟩; dsimp only
  let pIdx : Fin n → Idx := fun k ↦ (hsurjU (idx k)).choose
  have hu_eq : (fun k ↦ ((idx k)).1) = fun k ↦ ((bf (pIdx k)).1).1 :=
    funext fun k ↦ congrArg Subtype.val ((hsurjU (idx k)).choose_spec).symm
  rw [hu_eq]; exact hbf_all n pIdx φ

private lemma unitBallEquiv_preserves_ops {U V : Ultrafilter ℕ}
    (Φ₀ : {x : TracialMatrixUltraproduct U // ‖x‖ ≤ 1} ≃
      {y : TracialMatrixUltraproduct V // ‖y‖ ≤ 1})
    (hpart : IsPartialElem U V (fun x ↦ x) Φ₀) :
    (∀ (h0 : ‖(0 : TracialMatrixUltraproduct U)‖ ≤ 1), (Φ₀ ⟨0, h0⟩).1 = 0) ∧
    (∀ (h1 : ‖(1 : TracialMatrixUltraproduct U)‖ ≤ 1), (Φ₀ ⟨1, h1⟩).1 = 1) ∧
    (∀ x : {x : TracialMatrixUltraproduct U // ‖x‖ ≤ 1},
      (Φ₀ ⟨star x.1, (norm_star x.1).trans_le x.2⟩).1 = star (Φ₀ x).1) ∧
    (∀ x y : {x : TracialMatrixUltraproduct U // ‖x‖ ≤ 1},
      (Φ₀ ⟨x.1 * y.1, (norm_mul_le _ _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) x.2).trans y.2)⟩).1 = (Φ₀ x).1 * (Φ₀ y).1) ∧
    (∀ (x y : {x : TracialMatrixUltraproduct U // ‖x‖ ≤ 1})
      (hz : ‖((1 / 2 : ℚ) : ℂ) • (x.1 + y.1)‖ ≤ 1),
      (Φ₀ ⟨((1 / 2 : ℚ) : ℂ) • (x.1 + y.1), hz⟩).1 =
        ((1 / 2 : ℚ) : ℂ) • ((Φ₀ x).1 + (Φ₀ y).1)) ∧
    (∀ (c : ℂ) (hc : ‖c‖ ≤ 1) (x : {x : TracialMatrixUltraproduct U // ‖x‖ ≤ 1}),
      (Φ₀ ⟨c • x.1, (norm_smul _ _).trans_le
        ((mul_le_of_le_one_left (norm_nonneg _) hc).trans x.2)⟩).1 = c • (Φ₀ x).1) := by
  let BU := {x : TracialMatrixUltraproduct U // ‖x‖ ≤ 1}
  have hL2_dist : ∀ x y : BU,
      tracialL2NormCStar (tracialUltraproductTrace V) ((Φ₀ x).1 - (Φ₀ y).1) =
        tracialL2NormCStar (tracialUltraproductTrace U) (x.1 - y.1) := fun x y ↦ by
    have h := hpart 2 ![x, y] (.hsNorm (.add (.var 0) (.neg (.var 1))))
    dsimp [RatFormula.toTracial, RatTerm.toCStarTerm] at h
    rw [← sub_eq_add_neg, ← sub_eq_add_neg] at h
    exact h.symm
  have h0U : tracialL2NormCStar (tracialUltraproductTrace U) 0 = 0 := tracialL2NormCStar_zero _
  have h_zero : ∀ h0 : ‖(0 : TracialMatrixUltraproduct U)‖ ≤ 1, (Φ₀ ⟨0, h0⟩).1 = 0 := fun h0 ↦ by
    apply eq_zero_of_tracialL2NormCStar_eq_zero
    have h := hpart 1 ![⟨0, h0⟩] (.hsNorm (.var 0))
    simp only [RatFormula.toTracial, RatTerm.toCStarTerm, TracialMatrixFormula.evalTracial_hsNorm,
      CStarTerm.eval_var, Matrix.cons_val_zero, h0U] at h; exact h.symm
  have h_one : ∀ h1 : ‖(1 : TracialMatrixUltraproduct U)‖ ≤ 1, (Φ₀ ⟨1, h1⟩).1 = 1 := fun h1 ↦ by
    apply sub_eq_zero.mp (eq_zero_of_tracialL2NormCStar_eq_zero ?_)
    have h := hpart 1 ![⟨1, h1⟩] (.hsNorm (.add .one (.neg (.var 0))))
    simp only [RatFormula.toTracial, RatTerm.toCStarTerm, TracialMatrixFormula.evalTracial_hsNorm,
      CStarTerm.eval_add, CStarTerm.eval_one, CStarTerm.eval_neg, CStarTerm.eval_var,
      Matrix.cons_val_zero, ← sub_eq_add_neg, sub_self, h0U] at h
    rw [← tracialL2NormCStar_neg, neg_sub]; exact h.symm
  have h_star : ∀ x : BU, (Φ₀ ⟨star x.1, (norm_star x.1).trans_le x.2⟩).1 = star (Φ₀ x).1 :=
    fun x ↦ by
      apply sub_eq_zero.mp (eq_zero_of_tracialL2NormCStar_eq_zero ?_)
      have h := hpart 2 ![x, ⟨star x.1, (norm_star x.1).trans_le x.2⟩]
        (.hsNorm (.add (.star (.var 0)) (.neg (.var 1))))
      simp only [RatFormula.toTracial, RatTerm.toCStarTerm, TracialMatrixFormula.evalTracial_hsNorm,
        CStarTerm.eval_add, CStarTerm.eval_star, CStarTerm.eval_neg, CStarTerm.eval_var,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ← sub_eq_add_neg,
        sub_self, h0U] at h
      rw [← tracialL2NormCStar_neg, neg_sub]; exact h.symm
  have h_mul : ∀ x y : BU, (Φ₀ ⟨x.1 * y.1,
      (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) x.2).trans y.2)⟩).1 =
      (Φ₀ x).1 * (Φ₀ y).1 := fun x y ↦ by
    apply sub_eq_zero.mp (eq_zero_of_tracialL2NormCStar_eq_zero ?_)
    have h := hpart 3 ![x, y, ⟨x.1 * y.1,
      (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) x.2).trans y.2)⟩]
      (.hsNorm (.add (.mul (.var 0) (.var 1)) (.neg (.var 2))))
    simp only [RatFormula.toTracial, RatTerm.toCStarTerm, TracialMatrixFormula.evalTracial_hsNorm,
      CStarTerm.eval_add, CStarTerm.eval_mul, CStarTerm.eval_neg, CStarTerm.eval_var,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, ← sub_eq_add_neg,
      sub_self, h0U] at h
    rw [← tracialL2NormCStar_neg, neg_sub]; exact h.symm
  have h_mid : ∀ (x y : BU) (hz : ‖((1 / 2 : ℚ) : ℂ) • (x.1 + y.1)‖ ≤ 1),
      (Φ₀ ⟨((1 / 2 : ℚ) : ℂ) • (x.1 + y.1), hz⟩).1 =
      ((1 / 2 : ℚ) : ℂ) • ((Φ₀ x).1 + (Φ₀ y).1) := fun x y hz ↦ by
    apply sub_eq_zero.mp (eq_zero_of_tracialL2NormCStar_eq_zero ?_)
    let z : BU := ⟨((1 / 2 : ℚ) : ℂ) • (x.1 + y.1), hz⟩
    have h := hpart 3 ![x, y, z]
      (.hsNorm (.add (.add (.smul (1 / 2) 0 (.var 0)) (.smul (1 / 2) 0 (.var 1))) (.neg (.var 2))))
    simp only [RatFormula.toTracial, RatTerm.toCStarTerm, TracialMatrixFormula.evalTracial_hsNorm,
      CStarTerm.eval_add, CStarTerm.eval_smul, CStarTerm.eval_neg, CStarTerm.eval_var,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, ← sub_eq_add_neg,
      Rat.cast_zero, zero_mul, add_zero] at h
    have hsmul_add : ((1 / 2 : ℚ) : ℂ) • x.1 + ((1 / 2 : ℚ) : ℂ) • y.1 - z.1 = 0 := by
      change ((1 / 2 : ℚ) : ℂ) • x.1 + ((1 / 2 : ℚ) : ℂ) • y.1 -
        ((1 / 2 : ℚ) : ℂ) • (x.1 + y.1) = 0; rw [smul_add, sub_self]
    rw [hsmul_add, h0U] at h
    change tracialL2NormCStar (tracialUltraproductTrace V)
      ((Φ₀ z).1 - ((1 / 2 : ℚ) : ℂ) • ((Φ₀ x).1 + (Φ₀ y).1)) = 0
    rw [← tracialL2NormCStar_neg, neg_sub, smul_add]; exact h.symm
  have h_rat_smul : ∀ (a b : ℚ) (hc : ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ≤ 1) (x : BU),
      (Φ₀ ⟨((a : ℂ) + (b : ℂ) * Complex.I) • x.1,
        (norm_smul _ _).trans_le ((mul_le_of_le_one_left (norm_nonneg _) hc).trans x.2)⟩).1 =
      ((a : ℂ) + (b : ℂ) * Complex.I) • (Φ₀ x).1 := fun a b hc x ↦ by
    apply sub_eq_zero.mp (eq_zero_of_tracialL2NormCStar_eq_zero ?_)
    let z : BU := ⟨((a : ℂ) + (b : ℂ) * Complex.I) • x.1,
      (norm_smul _ _).trans_le ((mul_le_of_le_one_left (norm_nonneg _) hc).trans x.2)⟩
    have h := hpart 2 ![x, z] (.hsNorm (.add (.smul a b (.var 0)) (.neg (.var 1))))
    simp only [RatFormula.toTracial, RatTerm.toCStarTerm, TracialMatrixFormula.evalTracial_hsNorm,
      CStarTerm.eval_add, CStarTerm.eval_smul, CStarTerm.eval_neg, CStarTerm.eval_var,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ← sub_eq_add_neg] at h
    rw [sub_self, h0U] at h; rw [← tracialL2NormCStar_neg, neg_sub]; exact h.symm
  have hL2_V_add : ∀ y₁ y₂ : TracialMatrixUltraproduct V,
      tracialL2NormCStar (tracialUltraproductTrace V) (y₁ + y₂) ≤
        tracialL2NormCStar (tracialUltraproductTrace V) y₁ +
          tracialL2NormCStar (tracialUltraproductTrace V) y₂ := fun y₁ y₂ ↦ by
    obtain ⟨a₁, rfl⟩ := tracialQuotMk_surjective V y₁
    obtain ⟨a₂, rfl⟩ := tracialQuotMk_surjective V y₂
    rw [← map_add]; simp only [tracialL2NormCStar_tracialQuotMk_eq_hsUltralimit]
    exact hsUltralimit_add_le V a₁ a₂
  refine ⟨h_zero, h_one, h_star, h_mul, h_mid, fun c hc x ↦ ?_⟩
  apply sub_eq_zero.mp (eq_zero_of_tracialL2NormCStar_eq_zero ?_)
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (tracialL2NormCStar_nonneg _ _)
  let η : ℝ := min (1 / 2) (ε / 4)
  have hη_pos : 0 < η := lt_min (by norm_num) (by linarith)
  have hη_half : η ≤ 1 / 2 := min_le_left _ _; have hη_eps : η ≤ ε / 4 := min_le_right _ _
  let c' : ℂ := ((1 - η : ℝ) : ℂ) * c
  have hc'_norm : ‖c'‖ ≤ 1 - η := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact mul_le_of_le_one_right (by linarith) hc
  have hc'_sub : ‖c' - c‖ ≤ η := by
    have heq : c' - c = ((-η : ℝ) : ℂ) * c := by dsimp [c']; push_cast; ring
    rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonpos (by linarith), neg_neg]
    exact mul_le_of_le_one_right hη_pos.le hc
  obtain ⟨a, ha1, ha2⟩ :=
    exists_rat_btwn (sub_lt_self c'.re (div_pos hη_pos (by norm_num : (0 : ℝ) < 4)))
  obtain ⟨b, hb1, hb2⟩ :=
    exists_rat_btwn (sub_lt_self c'.im (div_pos hη_pos (by norm_num : (0 : ℝ) < 4)))
  let w : ℂ := (a : ℂ) + (b : ℂ) * Complex.I
  have hw_sub_c' : ‖w - c'‖ ≤ η / 2 := by
    have hre : |(w - c').re| < η / 4 := by
      simp only [w, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ratCast_re,
        Complex.ratCast_im, Complex.I_re, mul_zero, Complex.I_im, mul_one, sub_zero, abs_lt]
      constructor <;> linarith
    have him : |(w - c').im| < η / 4 := by
      simp only [w, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ratCast_re,
        Complex.ratCast_im, Complex.I_re, mul_zero, Complex.I_im, mul_one, zero_add, abs_lt]
      constructor <;> linarith
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
  have hw_norm : ‖w‖ ≤ 1 := by
    rw [show w = (w - c') + c' by ring]; exact (norm_add_le _ _).trans (by linarith)
  have hw_sub_c : ‖w - c‖ ≤ 2 * η := by
    rw [show w - c = (w - c') + (c' - c) by ring]; exact (norm_add_le _ _).trans (by linarith)
  let xw : BU := ⟨w • x.1,
    (norm_smul _ _).trans_le ((mul_le_of_le_one_left (norm_nonneg _) hw_norm).trans x.2)⟩
  let xc : BU := ⟨c • x.1,
    (norm_smul _ _).trans_le ((mul_le_of_le_one_left (norm_nonneg _) hc).trans x.2)⟩
  have hsplit : (Φ₀ xc).1 - c • (Φ₀ x).1 = ((Φ₀ xc).1 - (Φ₀ xw).1) + ((w - c) • (Φ₀ x).1) := by
    rw [h_rat_smul a b hw_norm x, sub_smul]; abel
  have hd1 : tracialL2NormCStar (tracialUltraproductTrace V) ((Φ₀ xc).1 - (Φ₀ xw).1) ≤ 2 * η := by
    rw [hL2_dist]
    have hsub : xc.1 - xw.1 = (c - w) • x.1 := by
      change c • x.1 - w • x.1 = (c - w) • x.1; rw [sub_smul]
    rw [hsub]
    exact (tracialL2NormCStar_le_norm _ (isTracialState_tracialUltraproductTrace U) _).trans
      (by rw [norm_smul, norm_sub_rev]
          exact (mul_le_of_le_one_right (norm_nonneg _) x.2).trans hw_sub_c)
  have hd2 : tracialL2NormCStar (tracialUltraproductTrace V) ((w - c) • (Φ₀ x).1) ≤ 2 * η :=
    (tracialL2NormCStar_le_norm _ (isTracialState_tracialUltraproductTrace V) _).trans
      (by rw [norm_smul]
          exact (mul_le_of_le_one_right (norm_nonneg _) (Φ₀ x).property).trans hw_sub_c)
  rw [hsplit]; exact (hL2_V_add _ _).trans (by linarith)

/-- Extend a partial elementary bijection between the closed operator-norm unit balls of
`TracialMatrixUltraproduct U` and `TracialMatrixUltraproduct V` to a unital `*`-algebra
isomorphism `TracialMatrixUltraproduct U ≃⋆ₐ[ℂ] TracialMatrixUltraproduct V`. -/
private noncomputable def starAlgEquiv_of_unitBallEquiv {U V : Ultrafilter ℕ}
    (Φ₀ : {x : TracialMatrixUltraproduct U // ‖x‖ ≤ 1} ≃
      {y : TracialMatrixUltraproduct V // ‖y‖ ≤ 1})
    (hpart : IsPartialElem U V (fun x ↦ x) Φ₀) :
    TracialMatrixUltraproduct U ≃⋆ₐ[ℂ] TracialMatrixUltraproduct V := by
  obtain ⟨h_zero, h_one, h_star, h_mul, h_mid, h_c_smul⟩ := unitBallEquiv_preserves_ops Φ₀ hpart
  let BU := {x : TracialMatrixUltraproduct U // ‖x‖ ≤ 1}
  let BV := {y : TracialMatrixUltraproduct V // ‖y‖ ≤ 1}
  have h0U : ‖(0 : TracialMatrixUltraproduct U)‖ ≤ 1 :=
    (norm_zero (E := TracialMatrixUltraproduct U)).trans_le zero_le_one
  have h1U : ‖(1 : TracialMatrixUltraproduct U)‖ ≤ 1 := by
    rw [← map_one (tracialQuotMk U), tracialQuotMk_apply]
    exact (TwoSidedIdeal.Quotient.norm_mk_le (tracialVanishingIdeal U) 1).trans
      (CStarLpProduct.norm_le_of_forall_le zero_le_one fun m ↦ by
        rw [norm_apply_eq_opNorm_seqMat, seqMat_one]; exact (opNorm_one (Nat.succ_pos m)).le)
  let scale : TracialMatrixUltraproduct U → ℝ := fun x ↦ max ‖x‖ 1
  have hscale_pos : ∀ x, 0 < scale x := fun x ↦ lt_max_of_lt_right zero_lt_one
  have hinv_le : ∀ {A : Type} [CStarAlgebra A] {R : ℝ} {x : A},
      0 < R → ‖x‖ ≤ R → ‖((R⁻¹ : ℝ) : ℂ) • x‖ ≤ 1 := fun hR hxR ↦ by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
    exact inv_mul_le_one_of_le₀ hxR hR.le
  let Φ_fun : TracialMatrixUltraproduct U → TracialMatrixUltraproduct V := fun x ↦
    ((scale x : ℝ) : ℂ) •
      (Φ₀ ⟨(((scale x)⁻¹ : ℝ) : ℂ) • x, hinv_le (hscale_pos x) (le_max_left _ _)⟩).1
  have hΦ_scale : ∀ (x : TracialMatrixUltraproduct U) (R : ℝ) (hR1 : 1 ≤ R) (hxR : ‖x‖ ≤ R),
      Φ_fun x = (R : ℂ) • (Φ₀ ⟨((R⁻¹ : ℝ) : ℂ) • x, hinv_le (by linarith) hxR⟩).1 := by
    intro x R hR1 hxR; have hR_pos : 0 < R := by linarith
    let t : ℝ := scale x / R
    have ht_norm : ‖(t : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (hscale_pos x).le hR_pos.le)]
      exact (div_le_one hR_pos).mpr (max_le hxR hR1)
    let u₀ : BU := ⟨(((scale x)⁻¹ : ℝ) : ℂ) • x, hinv_le (hscale_pos x) (le_max_left _ _)⟩
    have h_eq_u : (⟨((R⁻¹ : ℝ) : ℂ) • x, hinv_le hR_pos hxR⟩ : BU) =
        ⟨(t : ℂ) • u₀.1, (norm_smul _ _).trans_le
          ((mul_le_of_le_one_left (norm_nonneg _) ht_norm).trans u₀.2)⟩ := by
      ext; dsimp [u₀, t]; rw [smul_smul]
      exact congrArg (fun r : ℝ ↦ r • x) (by field_simp [(hscale_pos x).ne', hR_pos.ne'])
    rw [h_eq_u, h_c_smul (t : ℂ) ht_norm u₀]; dsimp [Φ_fun, u₀, t]
    simp only [smul_smul, mul_div_cancel₀ _ hR_pos.ne']
  have hΦ_unit : ∀ x : BU, Φ_fun x.1 = (Φ₀ x).1 := fun x ↦ by rw [hΦ_scale x.1 1 le_rfl x.2]; simp
  have hΦ_star : ∀ x, Φ_fun (star x) = star (Φ_fun x) := fun x ↦ by
    let R := scale x; have hR1 : 1 ≤ R := le_max_right _ _; have hxR : ‖x‖ ≤ R := le_max_left _ _
    have hstR : ‖star x‖ ≤ R := by simpa using hxR
    rw [hΦ_scale (star x) R hR1 hstR, hΦ_scale x R hR1 hxR]
    let u : BU := ⟨((R⁻¹ : ℝ) : ℂ) • x, hinv_le (by linarith) hxR⟩
    have hsu : (⟨((R⁻¹ : ℝ) : ℂ) • star x, hinv_le (by linarith) hstR⟩ : BU) =
        ⟨star u.1, (norm_star u.1).trans_le u.2⟩ := by ext; simp [u, star_smul]
    rw [hsu, h_star u, star_smul, Complex.star_def, Complex.conj_ofReal]
  have hhalf_norm : ‖((1 / 2 : ℚ) : ℂ)‖ = 1 / 2 := by norm_num
  have hreal_smul : ∀ (r : ℝ) (z : TracialMatrixUltraproduct U), r • z = (r : ℂ) • z :=
    fun r z ↦ (algebraMap_smul ℂ r z).symm
  have hreal_smul_V : ∀ (r : ℝ) (z : TracialMatrixUltraproduct V), r • z = (r : ℂ) • z :=
    fun r z ↦ (algebraMap_smul ℂ r z).symm
  have hΦ_add : ∀ x y, Φ_fun (x + y) = Φ_fun x + Φ_fun y := fun x y ↦ by
    let R2 : ℝ := max ‖x‖ ‖y‖ + 1; let R : ℝ := 2 * R2
    have hR2_1 : 1 ≤ R2 := by dsimp [R2]; linarith [norm_nonneg x, le_max_left ‖x‖ ‖y‖]
    have hR1 : 1 ≤ R := by dsimp [R]; linarith
    have hxR2 : ‖x‖ ≤ R2 := by dsimp [R2]; linarith [le_max_left ‖x‖ ‖y‖]
    have hyR2 : ‖y‖ ≤ R2 := by dsimp [R2]; linarith [le_max_right ‖x‖ ‖y‖]
    have hxyR : ‖x + y‖ ≤ R := (norm_add_le x y).trans (by dsimp [R]; linarith)
    let u : BU := ⟨((R2⁻¹ : ℝ) : ℂ) • x, hinv_le (by linarith) hxR2⟩
    let v : BU := ⟨((R2⁻¹ : ℝ) : ℂ) • y, hinv_le (by linarith) hyR2⟩
    have hmid_eq : (⟨((R⁻¹ : ℝ) : ℂ) • (x + y), hinv_le (by linarith) hxyR⟩ : BU) =
        ⟨((1 / 2 : ℚ) : ℂ) • (u.1 + v.1), by
          rw [norm_smul, hhalf_norm]; linarith [norm_add_le u.1 v.1, u.2, v.2]⟩ := by
      ext; dsimp [u, v, R]
      rw [hreal_smul, hreal_smul, hreal_smul, ← smul_add, smul_smul]
      exact congrArg (fun z : ℂ ↦ z • (x + y))
        (by push_cast; rw [mul_inv_rev, mul_comm, one_div])
    have hR_eq : (R : ℂ) * ((1 / 2 : ℚ) : ℂ) = (R2 : ℂ) := by dsimp [R]; push_cast; ring
    rw [hΦ_scale (x + y) R hR1 hxyR, hΦ_scale x R2 hR2_1 hxR2, hΦ_scale y R2 hR2_1 hyR2,
      hmid_eq, h_mid u v, smul_smul, hR_eq, smul_add]
  have hΦ_mul : ∀ x y, Φ_fun (x * y) = Φ_fun x * Φ_fun y := fun x y ↦ by
    let Rx := scale x; let Ry := scale y
    have hRx1 : 1 ≤ Rx := le_max_right _ _; have hRy1 : 1 ≤ Ry := le_max_right _ _
    have hxyR : ‖x * y‖ ≤ Rx * Ry := (norm_mul_le x y).trans
      (mul_le_mul (le_max_left _ _) (le_max_left _ _) (norm_nonneg _) (by linarith))
    let u : BU := ⟨((Rx⁻¹ : ℝ) : ℂ) • x, hinv_le (by linarith) (le_max_left _ _)⟩
    let v : BU := ⟨((Ry⁻¹ : ℝ) : ℂ) • y, hinv_le (by linarith) (le_max_left _ _)⟩
    have hprod_eq : (⟨(((Rx * Ry)⁻¹ : ℝ) : ℂ) • (x * y), hinv_le (by positivity) hxyR⟩ : BU) =
        ⟨u.1 * v.1,
          (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) u.2).trans v.2)⟩ := by
      ext; dsimp [u, v]; simp only [smul_mul_smul_comm, mul_inv, mul_comm Rx⁻¹ Ry⁻¹]
    rw [hΦ_scale (x * y) (Rx * Ry) (one_le_mul_of_one_le_of_one_le hRx1 hRy1) hxyR,
      hΦ_scale x Rx hRx1 (le_max_left _ _), hΦ_scale y Ry hRy1 (le_max_left _ _),
      hprod_eq, h_mul u v]; dsimp only [u, v]; rw [Complex.ofReal_mul, smul_mul_smul_comm]
  have hΦ_smul : ∀ (c : ℂ) (x : TracialMatrixUltraproduct U), Φ_fun (c • x) = c • Φ_fun x := by
    intro c x; let Rx := scale x; let Rc := ‖c‖ + 1
    have hRx1 : 1 ≤ Rx := le_max_right _ _
    have hRc1 : 1 ≤ Rc := by dsimp [Rc]; linarith [norm_nonneg c]
    have hcxR : ‖c • x‖ ≤ Rc * Rx := by
      rw [norm_smul]
      exact mul_le_mul (by dsimp [Rc]; linarith) (le_max_left _ _) (norm_nonneg _) (by linarith)
    let c' : ℂ := ((Rc⁻¹ : ℝ) : ℂ) * c
    have hc'_norm : ‖c'‖ ≤ 1 := by
      dsimp [c', Rc]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
      exact inv_mul_le_one_of_le₀ (by linarith) (by linarith)
    let u : BU := ⟨((Rx⁻¹ : ℝ) : ℂ) • x, hinv_le (by linarith) (le_max_left _ _)⟩
    have hcu_eq : (⟨(((Rc * Rx)⁻¹ : ℝ) : ℂ) • (c • x), hinv_le (by positivity) hcxR⟩ : BU) =
        ⟨c' • u.1, (norm_smul _ _).trans_le
          ((mul_le_of_le_one_left (norm_nonneg _) hc'_norm).trans u.2)⟩ := by
      ext; dsimp [c', u]
      rw [hreal_smul, hreal_smul, smul_smul, smul_smul]
      exact congrArg (fun z : ℂ ↦ z • x) (by push_cast; rw [mul_inv_rev]; ring)
    rw [hΦ_scale (c • x) (Rc * Rx) (one_le_mul_of_one_le_of_one_le hRc1 hRx1) hcxR,
      hΦ_scale x Rx hRx1 (le_max_left _ _), hcu_eq, h_c_smul c' hc'_norm u]
    dsimp [Φ_fun, u, c']
    rw [hreal_smul_V, hreal_smul_V, smul_smul, smul_smul]
    refine congrArg (fun z : ℂ ↦ z • (Φ₀ ⟨((Rx⁻¹ : ℝ) : ℂ) • x,
      hinv_le (by linarith) (le_max_left _ _)⟩).1) ?_
    push_cast; rw [mul_right_comm (Rc : ℂ) (Rx : ℂ), ← mul_assoc (Rc : ℂ),
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (by linarith)), one_mul]
  have hΦ_bij : Function.Bijective Φ_fun := by
    refine ⟨fun x₁ x₂ h ↦ ?_, fun y ↦ ?_⟩
    · have hsub : Φ_fun (x₁ - x₂) = 0 := by
        rw [sub_eq_add_neg, hΦ_add, show -x₂ = (-1 : ℂ) • x₂ by simp, hΦ_smul, h]; simp
      have h0' : (Φ₀ ⟨(((scale (x₁ - x₂))⁻¹ : ℝ) : ℂ) • (x₁ - x₂),
          hinv_le (hscale_pos _) (le_max_left _ _)⟩).1 = 0 :=
        smul_eq_zero.mp hsub |>.resolve_left (Complex.ofReal_ne_zero.mpr (hscale_pos _).ne')
      have hval := congrArg Subtype.val (Φ₀.injective (Subtype.ext (h0'.trans (h_zero h0U).symm)))
      dsimp at hval; simp only [smul_eq_zero, inv_eq_zero, (hscale_pos _).ne', false_or] at hval
      exact sub_eq_zero.mp hval
    · let R := max ‖y‖ 1; have hR1 : 1 ≤ R := le_max_right _ _
      let v : BV := ⟨((R⁻¹ : ℝ) : ℂ) • y, hinv_le (by linarith) (le_max_left _ _)⟩
      let u : BU := Φ₀.symm v; refine ⟨(R : ℂ) • u.1, ?_⟩
      rw [hΦ_smul, hΦ_unit u, congrArg Subtype.val (Φ₀.apply_symm_apply v)]
      change (R : ℂ) • ((R⁻¹ : ℝ) : ℂ) • y = y
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (by linarith),
        Complex.ofReal_one, one_smul]
  exact StarAlgEquiv.ofBijective
    ({ toFun := Φ_fun, map_one' := by simpa [h_one h1U] using hΦ_unit ⟨1, h1U⟩, map_mul' := hΦ_mul,
       map_zero' := by simpa [h_zero h0U] using hΦ_unit ⟨0, h0U⟩, map_add' := hΦ_add,
       commutes' := fun c ↦ by
         rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, hΦ_smul,
           show Φ_fun 1 = 1 by simpa [h_one h1U] using hΦ_unit ⟨1, h1U⟩],
       map_star' := hΦ_star } : TracialMatrixUltraproduct U →⋆ₐ[ℂ] TracialMatrixUltraproduct V)
    hΦ_bij

/-- **Continuum Hypothesis and Question 4.1**: assuming
`Cardinal.ContinuumHypothesis`, all nonprincipal tracial matrix ultraproducts are `*`-isomorphic
(`Question41`) if and only if they are elementarily equivalent (`TracialElemEquiv`). -/
theorem continuumHypothesis_imp_forall_tracialElemEquiv_iff_question41
    (hCH : Cardinal.ContinuumHypothesis) :
    (∀ U V : Ultrafilter ℕ, IsNonprincipal U → IsNonprincipal V → TracialElemEquiv U V) ↔
      Question41 := by
  refine ⟨fun hequiv U V hU hV ↦ ?_, fun hq U V hU hV σ ↦ ?_⟩
  · obtain ⟨Φ₀, hpart⟩ := exists_unitBallEquiv_isPartialElem hCH hU hV (hequiv U V hU hV)
    exact ⟨starAlgEquiv_of_unitBallEquiv Φ₀ hpart⟩
  · obtain ⟨Φ⟩ := hq U V hU hV; exact (σ.evalTracial_starAlgEquiv Φ).symm

end Question41AndCH

end Papers.arxiv_2511_07456
