module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonte Deakin and Ian Shillito,
   "Bi-intuitionistic logics through the abstract algebraic logic lens", arXiv:2503.17159v1
   (DeakinShillito.tex), https://arxiv.org/abs/2503.17159.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2503_17159.Kripke
public import Papers.arxiv_2503_17159.StrongAlg
public import Papers.arxiv_2503_17159.WeakEquiv

/-!
# Logics Preserving Truth and Degrees of Truth over Bi-Heyting Algebras

This module characterizes both strong and weak bi-intuitionistic logic as algebraic consequence
relations over the variety `biHeytingClass` of bi-Heyting algebras outside the standard
Blok–Pigozzi algebraizability framework: `sBIL` is the logic preserving truth (`preservesTruth`,
`biIntPresTruth`) over `biHeytingClass`, whereas `wBIL` is the logic preserving degrees of truth
(`preservesDegTruth`, `biIntPresDegTruth`) over `biHeytingClass`. Completeness of `wBIL` with
respect to degrees of truth uses the empty-context weak Lindenbaum–Tarski bi-Heyting algebra
`WLindenbaum` (`LT_w ∅`).

## Main declarations

- `Papers.arxiv_2503_17159.preservesTruth`, `Papers.arxiv_2503_17159.preservesTruth_def`,
  `Papers.arxiv_2503_17159.preservesTruth_iff`,
  `Papers.arxiv_2503_17159.preservesTruth_iff_eqConseq`,
  `Papers.arxiv_2503_17159.biIntPresTruth`, `Papers.arxiv_2503_17159.biIntPresTruth_def`,
  `Papers.arxiv_2503_17159.biIntPresTruth_entails_iff`,
  `Papers.arxiv_2503_17159.sBIHPrv_iff_preservesTruth`,
  `Papers.arxiv_2503_17159.sBIL_entails_iff_biIntPresTruth`: truth-preserving consequence over
  `biHeytingClass` and its coincidence with `sBIL`.
- `Papers.arxiv_2503_17159.algLe`, `Papers.arxiv_2503_17159.algLe_def`,
  `Papers.arxiv_2503_17159.algLe_iff`, `Papers.arxiv_2503_17159.algLe_iff_le`,
  `Papers.arxiv_2503_17159.preservesDegTruth`,
  `Papers.arxiv_2503_17159.preservesDegTruth_def`,
  `Papers.arxiv_2503_17159.preservesDegTruth_iff`,
  `Papers.arxiv_2503_17159.preservesDegTruth_biHeytingClass_iff`,
  `Papers.arxiv_2503_17159.biIntPresDegTruth`,
  `Papers.arxiv_2503_17159.biIntPresDegTruth_def`,
  `Papers.arxiv_2503_17159.biIntPresDegTruth_entails_iff`: degree-of-truth-preserving
  consequence packaged as a `SententialLogic biIntLang`.
- `Papers.arxiv_2503_17159.wEquiv`, `Papers.arxiv_2503_17159.wEquiv_def`,
  `Papers.arxiv_2503_17159.wEquiv_iff`, `Papers.arxiv_2503_17159.wBIHPrv.empty_and_congr`,
  `Papers.arxiv_2503_17159.wBIHPrv.empty_or_congr`,
  `Papers.arxiv_2503_17159.wLindenbaumCongruence`, `Papers.arxiv_2503_17159.WLindenbaum`,
  `Papers.arxiv_2503_17159.WLindenbaum.instBiheytingAlgebra`,
  `Papers.arxiv_2503_17159.WLindenbaum.biIntStructure_eq`,
  `Papers.arxiv_2503_17159.WLindenbaum.eval_eq_quotMk`,
  `Papers.arxiv_2503_17159.WLindenbaum.mem_biHeytingClass`,
  `Papers.arxiv_2503_17159.WLindenbaum.ulift_mem_biHeytingClass`: empty-context weak
  Lindenbaum–Tarski bi-Heyting algebra `LT_w ∅` and truth lemma.
- `Papers.arxiv_2503_17159.wBIHPrv.preservesDegTruth`,
  `Papers.arxiv_2503_17159.preservesDegTruth.wBIHPrv`,
  `Papers.arxiv_2503_17159.wBIHPrv_iff_preservesDegTruth`,
  `Papers.arxiv_2503_17159.wBIL_entails_iff_biIntPresDegTruth`: soundness and completeness of
  `wBIL` as the logic preserving degrees of truth over `biHeytingClass`.
- `Papers.arxiv_2503_17159.preservesTruth_var0_dn`,
  `Papers.arxiv_2503_17159.not_wBIHPrv_var0_dn`,
  `Papers.arxiv_2503_17159.wBIL_ne_biIntPresTruth`: two-world Kripke counterexample witnessing
  the separation between `wBIL` and truth preservation.

## Source correspondence

- `DeakinShillito.tex` (`arXiv:2503.17159v1`):
  - `\label{def:lpt}`: `Papers.arxiv_2503_17159.preservesTruth`,
    `Papers.arxiv_2503_17159.biIntPresTruth`.
  - Section 6 corollary (`Corollary 6.2`):
    `Papers.arxiv_2503_17159.sBIHPrv_iff_preservesTruth`,
    `Papers.arxiv_2503_17159.sBIL_entails_iff_biIntPresTruth`.
  - `\label{def:ptd}`: `Papers.arxiv_2503_17159.algLe`,
    `Papers.arxiv_2503_17159.preservesDegTruth`,
    `Papers.arxiv_2503_17159.biIntPresDegTruth`.
  - `\label{lem:walgtrulem}` and `LT_w ∅`:
    `Papers.arxiv_2503_17159.wEquiv`,
    `Papers.arxiv_2503_17159.wLindenbaumCongruence`,
    `Papers.arxiv_2503_17159.WLindenbaum`,
    `Papers.arxiv_2503_17159.WLindenbaum.instBiheytingAlgebra`,
    `Papers.arxiv_2503_17159.WLindenbaum.eval_eq_quotMk`.
  - `\label{thm:pdt}`:
    `Papers.arxiv_2503_17159.wBIHPrv.preservesDegTruth`,
    `Papers.arxiv_2503_17159.preservesDegTruth.wBIHPrv`,
    `Papers.arxiv_2503_17159.wBIHPrv_iff_preservesDegTruth`,
    `Papers.arxiv_2503_17159.wBIL_entails_iff_biIntPresDegTruth`.

## Formalization Notes

- In `DeakinShillito.tex` (`arXiv:2503.17159v1`, line 2515), the theorem statement prints `"The
  logic \wbil is the logic preserving
  truth over \biha."`, omitting `"degrees of"` even though the preceding sentence (line 2512) and
  the entire proof (lines 2518–2549) establish that `wBIL` is the logic preserving *degrees of*
  truth (`preservesDegTruth`). As formalized in
  `Papers.arxiv_2503_17159.wBIL_ne_biIntPresTruth`, `wBIL` does not coincide with truth
  preservation over `biHeytingClass`: `{p₀} ⊨_{truth} ¬~p₀` (`preservesTruth_var0_dn`), whereas
  `{p₀} ⊬_{wBIH} ¬~p₀` (`not_wBIHPrv_var0_dn`).
-/

public section

universe w

open FirstOrder FirstOrder.Language
open CategoryTheory (Bundled)

namespace Papers.arxiv_2503_17159

/-! ### 1. Logic Preserving Truth over `biHeytingClass` -/

section PreservesTruth

private lemma realize_top_structure (A : Type*) [biIntLang.Structure A] (v : ℕ → A) :
    BiIntFormula.top.realize v = Structure.funMap (L := biIntLang) topOp default := by
  rw [BiIntFormula.top_def, Term.realize_func]
  exact congrArg (Structure.funMap topOp) (funext finZeroElim)

/-- Truth-preserving semantic consequence `Γ ⊨_K^t φ` over a class `K` of `biIntLang`-structures:
every valuation sending all premises in `Γ` to the algebraic constant `⊤` also sends `φ` to `⊤`. -/
def preservesTruth (K : Set (Bundled.{w} biIntLang.Structure)) (Γ : Set BiIntFormula)
    (φ : BiIntFormula) : Prop :=
  ∀ A ∈ K, ∀ v : ℕ → A,
    (∀ γ ∈ Γ, γ.realize v = Structure.funMap topOp default) →
    φ.realize v = Structure.funMap topOp default

/-- Definitional equality for `preservesTruth`. -/
theorem preservesTruth_def (K : Set (Bundled.{w} biIntLang.Structure)) (Γ : Set BiIntFormula)
    (φ : BiIntFormula) :
    preservesTruth K Γ φ =
      (∀ A ∈ K, ∀ v : ℕ → A,
        (∀ γ ∈ Γ, γ.realize v = Structure.funMap topOp default) →
        φ.realize v = Structure.funMap topOp default) := by rfl

@[simp, grind =] theorem preservesTruth_iff (K : Set (Bundled.{w} biIntLang.Structure))
    (Γ : Set BiIntFormula) (φ : BiIntFormula) :
    preservesTruth K Γ φ ↔
      ∀ A ∈ K, ∀ v : ℕ → A,
        (∀ γ ∈ Γ, γ.realize v = Structure.funMap topOp default) →
        φ.realize v = Structure.funMap topOp default := by rfl

/-- `preservesTruth K Γ φ` coincides with equational consequence
`{γ = ⊤ | γ ∈ Γ} ⊨_K (φ = ⊤)`. -/
theorem preservesTruth_iff_eqConseq (K : Set (Bundled.{w} biIntLang.Structure))
    (Γ : Set BiIntFormula) (φ : BiIntFormula) :
    preservesTruth K Γ φ ↔
      EqConseq K ((fun γ ↦ (γ, BiIntFormula.top)) '' Γ) (φ, BiIntFormula.top) := by
  rw [preservesTruth_iff, eqConseq_iff]
  refine ⟨fun h A hA v hv ↦ ?_, fun h A hA v hv ↦ ?_⟩
  · dsimp only
    rw [realize_top_structure]
    refine h A hA v fun γ hγ ↦ ?_
    have hγ' := hv (γ, BiIntFormula.top) ⟨γ, hγ, rfl⟩
    dsimp only at hγ'
    rwa [realize_top_structure] at hγ'
  · rw [← realize_top_structure A v]
    refine h A hA v ?_
    rintro _ ⟨γ, hγ, rfl⟩
    dsimp only
    rw [realize_top_structure]
    exact hv γ hγ

/-- Identity law `(I)` for truth-preserving consequence `preservesTruth`. -/
theorem preservesTruth.id {K : Set (Bundled.{w} biIntLang.Structure)}
    {Γ : Set BiIntFormula} {φ : BiIntFormula} (h : φ ∈ Γ) : preservesTruth K Γ φ := by
  rw [preservesTruth_iff]
  exact fun _ _ _ hv ↦ hv φ h

/-- Monotonicity law `(M)` for truth-preserving consequence `preservesTruth`. -/
theorem preservesTruth.mono {K : Set (Bundled.{w} biIntLang.Structure)}
    {Γ Δ : Set BiIntFormula} {φ : BiIntFormula} (h : preservesTruth K Γ φ) (hsub : Γ ⊆ Δ) :
    preservesTruth K Δ φ := by
  rw [preservesTruth_iff] at h ⊢
  exact fun A hA v hv ↦ h A hA v fun γ hγ ↦ hv γ (hsub hγ)

/-- Cut law `(C)` for truth-preserving consequence `preservesTruth`. -/
theorem preservesTruth.cut {K : Set (Bundled.{w} biIntLang.Structure)}
    {Γ Δ : Set BiIntFormula} {φ : BiIntFormula} (h : preservesTruth K Γ φ)
    (hΓ : ∀ ψ ∈ Γ, preservesTruth K Δ ψ) : preservesTruth K Δ φ := by
  rw [preservesTruth_iff] at h ⊢
  exact fun A hA v hv ↦ h A hA v fun γ hγ ↦ (preservesTruth_iff K Δ γ).mp (hΓ γ hγ) A hA v hv

/-- Substitution invariance `(S)` for truth-preserving consequence `preservesTruth`. -/
theorem preservesTruth.subst {K : Set (Bundled.{w} biIntLang.Structure)}
    {Γ : Set BiIntFormula} {φ : BiIntFormula} (σ : ℕ → BiIntFormula)
    (h : preservesTruth K Γ φ) :
    preservesTruth K ((fun t ↦ t.subst σ) '' Γ) (φ.subst σ) := by
  rw [preservesTruth_iff] at h ⊢
  intro A hA v hv
  rw [Term.realize_subst]
  refine h A hA (fun n ↦ (σ n).realize v) fun γ hγ ↦ ?_
  rw [← Term.realize_subst]
  exact hv (γ.subst σ) ⟨γ, hγ, rfl⟩

/-- The logic preserving truth over `biHeytingClass.{w}`, packaged as a
`SententialLogic biIntLang`. -/
def biIntPresTruth : SententialLogic biIntLang :=
  SententialLogic.mkOfEntails (preservesTruth biHeytingClass.{w})
    (fun h ↦ preservesTruth.id h)
    (fun h hsub ↦ preservesTruth.mono h hsub)
    (fun h hΓ ↦ preservesTruth.cut h hΓ)
    (fun σ h ↦ preservesTruth.subst σ h)

/-- Definitional equality for `biIntPresTruth`. -/
theorem biIntPresTruth_def :
    biIntPresTruth.{w} =
      SententialLogic.mkOfEntails (preservesTruth biHeytingClass.{w})
        (fun h ↦ preservesTruth.id h)
        (fun h hsub ↦ preservesTruth.mono h hsub)
        (fun h hΓ ↦ preservesTruth.cut h hΓ)
        (fun σ h ↦ preservesTruth.subst σ h) := by rfl

@[simp, grind =] theorem biIntPresTruth_entails_iff (Γ : Set BiIntFormula) (φ : BiIntFormula) :
    biIntPresTruth.{w}.entails Γ φ ↔ preservesTruth biHeytingClass.{w} Γ φ := by rfl

/-- `sBIHPrv` coincides with truth preservation over `biHeytingClass.{w}`. -/
theorem sBIHPrv_iff_preservesTruth (Γ : Set BiIntFormula) (φ : BiIntFormula) :
    sBIHPrv Γ φ ↔ preservesTruth biHeytingClass.{w} Γ φ := by
  rw [preservesTruth_iff_eqConseq]
  exact ⟨sBIHPrv.eqConseq_biHeytingClass, sBIHPrv.complete_biHeytingClass⟩

/-- `sBIL` is the logic preserving truth over `biHeytingClass.{w}`. -/
theorem sBIL_entails_iff_biIntPresTruth (Γ : Set BiIntFormula) (φ : BiIntFormula) :
    sBIL.entails Γ φ ↔ biIntPresTruth.{w}.entails Γ φ := by
  rw [sBIL_entails_iff, biIntPresTruth_entails_iff]
  exact sBIHPrv_iff_preservesTruth Γ φ

end PreservesTruth

/-! ### 2. Logic Preserving Degrees of Truth over `biHeytingClass` -/

section PreservesDegTruth

/-- Canonical algebraic lattice ordering `x ≤ y` defined purely in the signature of `biIntLang`
by `x = x ∧ y`. -/
def algLe (A : Type*) [biIntLang.Structure A] (x y : A) : Prop :=
  x = Structure.funMap andOp ![x, y]

/-- Definitional equality for `algLe`. -/
theorem algLe_def (A : Type*) [biIntLang.Structure A] (x y : A) :
    algLe A x y = (x = Structure.funMap andOp ![x, y]) := by rfl

@[simp, grind =] theorem algLe_iff (A : Type*) [biIntLang.Structure A] (x y : A) :
    algLe A x y ↔ x = Structure.funMap andOp ![x, y] := by rfl

/-- When the `biIntLang`-structure on `A` comes from a `BiheytingAlgebra`, `algLe A x y`
coincides with `x ≤ y`. -/
theorem algLe_iff_le_of_eq {A : Type w} [BiheytingAlgebra A] {str : biIntLang.Structure A}
    (hstr : biIntStructureOfBiheyting A = str) (x y : A) :
    @algLe A str x y ↔ x ≤ y := by
  subst hstr
  rw [algLe_iff]
  change x = x ⊓ y ↔ x ≤ y
  rw [eq_comm, inf_eq_left]

/-- Specialization of `algLe_iff_le_of_eq` to `biIntStructureOfBiheyting A`. -/
theorem algLe_iff_le {A : Type w} [BiheytingAlgebra A] (x y : A) :
    @algLe A (biIntStructureOfBiheyting A) x y ↔ x ≤ y :=
  algLe_iff_le_of_eq rfl x y

/-- Specialization of `algLe_iff_le_of_eq` to a bundled `A : Bundled.{w} biIntLang.Structure`. -/
theorem algLe_iff_le_bundled (A : Bundled.{w} biIntLang.Structure) [BiheytingAlgebra A]
    (hstr : biIntStructureOfBiheyting A = A.str) (x y : A) :
    algLe A x y ↔ x ≤ y :=
  algLe_iff_le_of_eq hstr x y

/-- Finitary degree-of-truth-preserving consequence `Γ ⊨_K^{pdt} φ` over a class `K` of
`biIntLang`-structures: there is a finite subset `Γ' ⊆ Γ` such that in every `A ∈ K`, any lower
bound `a` of `{v̄(γ) | γ ∈ Γ'}` satisfies `a ≤ v̄(φ)`. -/
def preservesDegTruth (K : Set (Bundled.{w} biIntLang.Structure)) (Γ : Set BiIntFormula)
    (φ : BiIntFormula) : Prop :=
  ∃ Γ' : Finset BiIntFormula, (Γ' : Set BiIntFormula) ⊆ Γ ∧
    ∀ A ∈ K, ∀ v : ℕ → A, ∀ a : A,
      (∀ γ ∈ Γ', algLe A a (γ.realize v)) → algLe A a (φ.realize v)

/-- Definitional equality for `preservesDegTruth`. -/
theorem preservesDegTruth_def (K : Set (Bundled.{w} biIntLang.Structure))
    (Γ : Set BiIntFormula) (φ : BiIntFormula) :
    preservesDegTruth K Γ φ =
      (∃ Γ' : Finset BiIntFormula, (Γ' : Set BiIntFormula) ⊆ Γ ∧
        ∀ A ∈ K, ∀ v : ℕ → A, ∀ a : A,
          (∀ γ ∈ Γ', algLe A a (γ.realize v)) → algLe A a (φ.realize v)) := by rfl

@[simp, grind =] theorem preservesDegTruth_iff (K : Set (Bundled.{w} biIntLang.Structure))
    (Γ : Set BiIntFormula) (φ : BiIntFormula) :
    preservesDegTruth K Γ φ ↔
      ∃ Γ' : Finset BiIntFormula, (Γ' : Set BiIntFormula) ⊆ Γ ∧
        ∀ A ∈ K, ∀ v : ℕ → A, ∀ a : A,
          (∀ γ ∈ Γ', algLe A a (γ.realize v)) → algLe A a (φ.realize v) := by rfl

/-- Characterization of `preservesDegTruth biHeytingClass.{w} Γ φ` directly in terms of Mathlib
`BiheytingAlgebra` instances and `≤`. -/
theorem preservesDegTruth_biHeytingClass_iff (Γ : Set BiIntFormula) (φ : BiIntFormula) :
    preservesDegTruth biHeytingClass.{w} Γ φ ↔
      ∃ Γ' : Finset BiIntFormula, (Γ' : Set BiIntFormula) ⊆ Γ ∧
        ∀ {A : Type w} [BiheytingAlgebra A] (v : ℕ → A) (a : A),
          (∀ γ ∈ Γ', a ≤ @Term.realize biIntLang A (biIntStructureOfBiheyting A) ℕ v γ) →
            a ≤ @Term.realize biIntLang A (biIntStructureOfBiheyting A) ℕ v φ := by
  rw [preservesDegTruth_iff]
  refine ⟨fun ⟨Γ', hsub, h⟩ ↦ ⟨Γ', hsub, fun {A} inst v a ha ↦ ?_⟩,
    fun ⟨Γ', hsub, h⟩ ↦ ⟨Γ', hsub, fun A hA v a ha ↦ ?_⟩⟩
  · let _ : BiheytingAlgebra A := inst
    let _ : biIntLang.Structure A := biIntStructureOfBiheyting A
    have hA : Bundled.of (c := biIntLang.Structure) A ∈ biHeytingClass.{w} :=
      mem_biHeytingClass_iff.mpr ⟨inst, rfl⟩
    have hres := h (Bundled.of (c := biIntLang.Structure) A) hA v a fun γ hγ ↦
      (algLe_iff_le a (Term.realize (L := biIntLang) v γ)).mpr (ha γ hγ)
    exact (algLe_iff_le a (Term.realize (L := biIntLang) v φ)).mp hres
  · rcases mem_biHeytingClass_iff.mp hA with ⟨inst, hstr⟩
    let _ : BiheytingAlgebra A := inst
    have hreal : ∀ t : BiIntFormula,
        @Term.realize biIntLang A A.str ℕ v t =
          @Term.realize biIntLang A (biIntStructureOfBiheyting A) ℕ v t := fun t ↦ by
      rw [← hstr]
    rw [algLe_iff_le_bundled A hstr, hreal φ]
    refine h v a fun γ hγ ↦ ?_
    rw [← hreal γ, ← algLe_iff_le_bundled A hstr]
    exact ha γ hγ

/-- Identity law `(I)` for degree-of-truth-preserving consequence `preservesDegTruth`. -/
theorem preservesDegTruth.id {K : Set (Bundled.{w} biIntLang.Structure)}
    {Γ : Set BiIntFormula} {φ : BiIntFormula} (h : φ ∈ Γ) : preservesDegTruth K Γ φ := by
  rw [preservesDegTruth_iff]
  exact ⟨{φ}, by simpa using h, fun _ _ _ _ ha ↦ ha φ (Finset.mem_singleton_self φ)⟩

/-- Monotonicity law `(M)` for degree-of-truth-preserving consequence `preservesDegTruth`. -/
theorem preservesDegTruth.mono {K : Set (Bundled.{w} biIntLang.Structure)}
    {Γ Δ : Set BiIntFormula} {φ : BiIntFormula} (h : preservesDegTruth K Γ φ) (hsub : Γ ⊆ Δ) :
    preservesDegTruth K Δ φ := by
  rw [preservesDegTruth_iff] at h ⊢
  rcases h with ⟨Γ', hΓ', hsem⟩
  exact ⟨Γ', hΓ'.trans hsub, hsem⟩

/-- Cut law `(C)` for degree-of-truth-preserving consequence `preservesDegTruth`. -/
theorem preservesDegTruth.cut {K : Set (Bundled.{w} biIntLang.Structure)}
    {Γ Δ : Set BiIntFormula} {φ : BiIntFormula} (h : preservesDegTruth K Γ φ)
    (hΓ : ∀ ψ ∈ Γ, preservesDegTruth K Δ ψ) : preservesDegTruth K Δ φ := by
  classical
  rw [preservesDegTruth_iff] at h ⊢
  rcases h with ⟨Γ', hΓ', hsem⟩
  let pick (γ : BiIntFormula) : Finset BiIntFormula :=
    if hmem : γ ∈ Γ then ((preservesDegTruth_iff K Δ γ).mp (hΓ γ hmem)).choose else ∅
  refine ⟨Γ'.biUnion pick, ?_, fun A hA v a ha ↦ ?_⟩
  · intro δ hδ
    simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe] at hδ
    rcases hδ with ⟨γ, hγ, hδp⟩
    have hγΓ : γ ∈ Γ := hΓ' hγ
    have hpick : pick γ = ((preservesDegTruth_iff K Δ γ).mp (hΓ γ hγΓ)).choose := by
      dsimp [pick]
      split_ifs
      rfl
    rw [hpick] at hδp
    exact ((preservesDegTruth_iff K Δ γ).mp (hΓ γ hγΓ)).choose_spec.1 hδp
  · refine hsem A hA v a fun γ hγ ↦ ?_
    have hγΓ : γ ∈ Γ := hΓ' hγ
    have hpick : pick γ = ((preservesDegTruth_iff K Δ γ).mp (hΓ γ hγΓ)).choose := by
      dsimp [pick]
      split_ifs
      rfl
    refine ((preservesDegTruth_iff K Δ γ).mp (hΓ γ hγΓ)).choose_spec.2 A hA v a fun δ hδ ↦ ?_
    apply ha δ
    exact Finset.mem_biUnion.mpr ⟨γ, hγ, hpick ▸ hδ⟩

/-- Substitution invariance `(S)` for degree-of-truth-preserving consequence
`preservesDegTruth`. -/
theorem preservesDegTruth.subst {K : Set (Bundled.{w} biIntLang.Structure)}
    {Γ : Set BiIntFormula} {φ : BiIntFormula} (σ : ℕ → BiIntFormula)
    (h : preservesDegTruth K Γ φ) :
    preservesDegTruth K ((fun t ↦ t.subst σ) '' Γ) (φ.subst σ) := by
  classical
  rw [preservesDegTruth_iff] at h ⊢
  rcases h with ⟨Γ', hΓ', hsem⟩
  refine ⟨Γ'.image (·.subst σ), ?_, fun A hA v a ha ↦ ?_⟩
  · simpa only [Finset.coe_image] using Set.image_mono hΓ'
  · rw [Term.realize_subst]
    refine hsem A hA (fun n ↦ (σ n).realize v) a fun γ hγ ↦ ?_
    rw [← Term.realize_subst]
    exact ha (γ.subst σ) (Finset.mem_image_of_mem _ hγ)

/-- The logic preserving degrees of truth over `biHeytingClass.{w}`, packaged as a
`SententialLogic biIntLang`. -/
def biIntPresDegTruth : SententialLogic biIntLang :=
  SententialLogic.mkOfEntails (preservesDegTruth biHeytingClass.{w})
    (fun h ↦ preservesDegTruth.id h)
    (fun h hsub ↦ preservesDegTruth.mono h hsub)
    (fun h hΓ ↦ preservesDegTruth.cut h hΓ)
    (fun σ h ↦ preservesDegTruth.subst σ h)

/-- Definitional equality for `biIntPresDegTruth`. -/
theorem biIntPresDegTruth_def :
    biIntPresDegTruth.{w} =
      SententialLogic.mkOfEntails (preservesDegTruth biHeytingClass.{w})
        (fun h ↦ preservesDegTruth.id h)
        (fun h hsub ↦ preservesDegTruth.mono h hsub)
        (fun h hΓ ↦ preservesDegTruth.cut h hΓ)
        (fun σ h ↦ preservesDegTruth.subst σ h) := by rfl

@[simp, grind =] theorem biIntPresDegTruth_entails_iff (Γ : Set BiIntFormula) (φ : BiIntFormula) :
    biIntPresDegTruth.{w}.entails Γ φ ↔ preservesDegTruth biHeytingClass.{w} Γ φ := by rfl

end PreservesDegTruth

/-! ### 3. Weak Lindenbaum–Tarski Algebra `WLindenbaum` (`LT_w ∅`) -/

section WeakLindenbaum

/-- Empty-context weak bi-intuitionistic equivalence: `wBIHPrv ∅ (φ ↔ ψ)`. -/
def wEquiv (φ ψ : BiIntFormula) : Prop :=
  wBIHPrv ∅ (φ.biimp ψ)

/-- Definitional equality for `wEquiv`. -/
theorem wEquiv_def (φ ψ : BiIntFormula) :
    wEquiv φ ψ = wBIHPrv ∅ (φ.biimp ψ) := by rfl

@[simp, grind =] theorem wEquiv_iff (φ ψ : BiIntFormula) :
    wEquiv φ ψ ↔ wBIHPrv ∅ (φ.biimp ψ) := by rfl

private lemma wBIHPrv_and_mono {Γ : Set BiIntFormula} {φ₁ φ₂ ψ₁ ψ₂ : BiIntFormula}
    (hφ : wBIHPrv Γ (φ₁.imp φ₂)) (hψ : wBIHPrv Γ (ψ₁.imp ψ₂)) :
    wBIHPrv Γ ((φ₁.and ψ₁).imp (φ₂.and ψ₂)) :=
  wBIHPrv.mp
    (wBIHPrv.imp_trans (wBIHPrv.ax (.a7 φ₁ ψ₁)) hψ)
    (wBIHPrv.mp
      (wBIHPrv.imp_trans (wBIHPrv.ax (.a6 φ₁ ψ₁)) hφ)
      (wBIHPrv.ax (.a8 φ₂ ψ₂ (φ₁.and ψ₁))))

/-- Congruence of conjunction with respect to bi-implication in empty context for `wBIHPrv`. -/
theorem wBIHPrv.empty_and_congr {φ₁ φ₂ ψ₁ ψ₂ : BiIntFormula}
    (hφ : wBIHPrv ∅ (φ₁.biimp φ₂)) (hψ : wBIHPrv ∅ (ψ₁.biimp ψ₂)) :
    wBIHPrv ∅ ((φ₁.and ψ₁).biimp (φ₂.and ψ₂)) :=
  wBIHPrv.and_intro
    (wBIHPrv_and_mono (wBIHPrv.and_elim_left hφ) (wBIHPrv.and_elim_left hψ))
    (wBIHPrv_and_mono (wBIHPrv.and_elim_right hφ) (wBIHPrv.and_elim_right hψ))

private lemma wBIHPrv_or_mono {Γ : Set BiIntFormula} {φ₁ φ₂ ψ₁ ψ₂ : BiIntFormula}
    (hφ : wBIHPrv Γ (φ₁.imp φ₂)) (hψ : wBIHPrv Γ (ψ₁.imp ψ₂)) :
    wBIHPrv Γ ((φ₁.or ψ₁).imp (φ₂.or ψ₂)) :=
  wBIHPrv.mp
    (wBIHPrv.imp_trans hψ (wBIHPrv.ax (.a4 φ₂ ψ₂)))
    (wBIHPrv.mp
      (wBIHPrv.imp_trans hφ (wBIHPrv.ax (.a3 φ₂ ψ₂)))
      (wBIHPrv.ax (.a5 φ₁ ψ₁ (φ₂.or ψ₂))))

/-- Congruence of disjunction with respect to bi-implication in empty context for `wBIHPrv`. -/
theorem wBIHPrv.empty_or_congr {φ₁ φ₂ ψ₁ ψ₂ : BiIntFormula}
    (hφ : wBIHPrv ∅ (φ₁.biimp φ₂)) (hψ : wBIHPrv ∅ (ψ₁.biimp ψ₂)) :
    wBIHPrv ∅ ((φ₁.or ψ₁).biimp (φ₂.or ψ₂)) :=
  wBIHPrv.and_intro
    (wBIHPrv_or_mono (wBIHPrv.and_elim_left hφ) (wBIHPrv.and_elim_left hψ))
    (wBIHPrv_or_mono (wBIHPrv.and_elim_right hφ) (wBIHPrv.and_elim_right hψ))

private lemma wFunMap_term_top (x : Fin 0 → BiIntFormula) :
    @Structure.funMap biIntLang BiIntFormula _ 0 topOp x = BiIntFormula.top := by
  rw [BiIntFormula.top_def]
  exact congrArg (Term.func topOp) (funext finZeroElim)

private lemma wFunMap_term_bot (x : Fin 0 → BiIntFormula) :
    @Structure.funMap biIntLang BiIntFormula _ 0 botOp x = BiIntFormula.bot := by
  rw [BiIntFormula.bot_def]
  exact congrArg (Term.func botOp) (funext finZeroElim)

private lemma wFunMap_term_and (x : Fin 2 → BiIntFormula) :
    @Structure.funMap biIntLang BiIntFormula _ 2 andOp x = (x 0).and (x 1) := by
  rw [BiIntFormula.and_def, Functions.apply₂]
  exact congrArg (Term.func andOp) (funext (Fin.cases rfl (Fin.cases rfl finZeroElim)))

private lemma wFunMap_term_or (x : Fin 2 → BiIntFormula) :
    @Structure.funMap biIntLang BiIntFormula _ 2 orOp x = (x 0).or (x 1) := by
  rw [BiIntFormula.or_def, Functions.apply₂]
  exact congrArg (Term.func orOp) (funext (Fin.cases rfl (Fin.cases rfl finZeroElim)))

private lemma wFunMap_term_imp (x : Fin 2 → BiIntFormula) :
    @Structure.funMap biIntLang BiIntFormula _ 2 impOp x = (x 0).imp (x 1) := by
  rw [BiIntFormula.imp_def, Functions.apply₂]
  exact congrArg (Term.func impOp) (funext (Fin.cases rfl (Fin.cases rfl finZeroElim)))

private lemma wFunMap_term_excl (x : Fin 2 → BiIntFormula) :
    @Structure.funMap biIntLang BiIntFormula _ 2 exclOp x = (x 0).excl (x 1) := by
  rw [BiIntFormula.excl_def, Functions.apply₂]
  exact congrArg (Term.func exclOp) (funext (Fin.cases rfl (Fin.cases rfl finZeroElim)))

/-- The `biIntLang`-congruence on `BiIntFormula` determined by empty-context equivalence
`wEquiv`. -/
@[expose] def wLindenbaumCongruence : biIntLang.Congruence BiIntFormula where
  toSetoid := ⟨wEquiv,
    ⟨fun φ ↦ (wEquiv_iff φ φ).mpr (wBIHPrv.biimp_refl ∅ φ),
     fun h ↦ (wEquiv_iff _ _).mpr (wBIHPrv.biimp_symm ((wEquiv_iff _ _).mp h)),
     fun h₁ h₂ ↦ (wEquiv_iff _ _).mpr
       (wBIHPrv.biimp_trans ((wEquiv_iff _ _).mp h₁) ((wEquiv_iff _ _).mp h₂))⟩⟩
  fun_equiv' {n} f {x y} h := by
    cases f with
    | top =>
      rw [wFunMap_term_top, wFunMap_term_top]
      exact (wEquiv_iff _ _).mpr (wBIHPrv.biimp_refl ∅ _)
    | bot =>
      rw [wFunMap_term_bot, wFunMap_term_bot]
      exact (wEquiv_iff _ _).mpr (wBIHPrv.biimp_refl ∅ _)
    | and =>
      rw [wFunMap_term_and, wFunMap_term_and]
      exact (wEquiv_iff _ _).mpr
        (wBIHPrv.empty_and_congr ((wEquiv_iff _ _).mp (h 0)) ((wEquiv_iff _ _).mp (h 1)))
    | or =>
      rw [wFunMap_term_or, wFunMap_term_or]
      exact (wEquiv_iff _ _).mpr
        (wBIHPrv.empty_or_congr ((wEquiv_iff _ _).mp (h 0)) ((wEquiv_iff _ _).mp (h 1)))
    | imp =>
      rw [wFunMap_term_imp, wFunMap_term_imp]
      exact (wEquiv_iff _ _).mpr
        (wBIHPrv.imp_congr ((wEquiv_iff _ _).mp (h 0)) ((wEquiv_iff _ _).mp (h 1)))
    | excl =>
      rw [wFunMap_term_excl, wFunMap_term_excl]
      exact (wEquiv_iff _ _).mpr
        (wBIHPrv.empty_excl_congr ((wEquiv_iff _ _).mp (h 0)) ((wEquiv_iff _ _).mp (h 1)))

/-- Definitional equality for `wLindenbaumCongruence`. -/
theorem wLindenbaumCongruence_def :
    (wLindenbaumCongruence : BiIntFormula → BiIntFormula → Prop) = wEquiv := by rfl

@[simp, grind =] theorem wLindenbaumCongruence_rel (φ ψ : BiIntFormula) :
    wLindenbaumCongruence φ ψ ↔ wBIHPrv ∅ (φ.biimp ψ) := by rfl

/-- Carrier of the empty-context weak Lindenbaum–Tarski algebra `LT_w ∅` for `wBIL`. -/
abbrev WLindenbaum : Type := wLindenbaumCongruence.Quotient

namespace WLindenbaum

private lemma quotMk_eq_quotMk_iff {φ ψ : BiIntFormula} :
    wLindenbaumCongruence.toQuotient φ = wLindenbaumCongruence.toQuotient ψ ↔
      wBIHPrv ∅ (φ.biimp ψ) :=
  Congruence.toQuotient_eq_iff

/-- Canonical `BiheytingAlgebra` structure on the empty-context weak Lindenbaum–Tarski quotient
`WLindenbaum` (`LT_w ∅`). -/
instance instBiheytingAlgebra : BiheytingAlgebra WLindenbaum :=
  let leRel : WLindenbaum → WLindenbaum → Prop :=
    Quotient.lift₂ (fun φ ψ ↦ wBIHPrv ∅ (φ.imp ψ)) fun _ _ _ _ hφ hψ ↦ propext
      ⟨fun h ↦ wBIHPrv.imp_trans (wBIHPrv.and_elim_right ((wLindenbaumCongruence_rel _ _).mp hφ))
          (wBIHPrv.imp_trans h (wBIHPrv.and_elim_left ((wLindenbaumCongruence_rel _ _).mp hψ))),
       fun h ↦ wBIHPrv.imp_trans (wBIHPrv.and_elim_left ((wLindenbaumCongruence_rel _ _).mp hφ))
          (wBIHPrv.imp_trans h (wBIHPrv.and_elim_right ((wLindenbaumCongruence_rel _ _).mp hψ)))⟩
  let topOp' : WLindenbaum := wLindenbaumCongruence.toQuotient BiIntFormula.top
  let botOp' : WLindenbaum := wLindenbaumCongruence.toQuotient BiIntFormula.bot
  let infOp' : WLindenbaum → WLindenbaum → WLindenbaum :=
    Quotient.lift₂ (fun φ ψ ↦ wLindenbaumCongruence.toQuotient (φ.and ψ))
      fun _ _ _ _ h₁ h₂ ↦ Congruence.toQuotient_eq_iff.mpr
        ((wLindenbaumCongruence_rel _ _).mpr
          (wBIHPrv.empty_and_congr ((wLindenbaumCongruence_rel _ _).mp h₁)
            ((wLindenbaumCongruence_rel _ _).mp h₂)))
  let supOp' : WLindenbaum → WLindenbaum → WLindenbaum :=
    Quotient.lift₂ (fun φ ψ ↦ wLindenbaumCongruence.toQuotient (φ.or ψ))
      fun _ _ _ _ h₁ h₂ ↦ Congruence.toQuotient_eq_iff.mpr
        ((wLindenbaumCongruence_rel _ _).mpr
          (wBIHPrv.empty_or_congr ((wLindenbaumCongruence_rel _ _).mp h₁)
            ((wLindenbaumCongruence_rel _ _).mp h₂)))
  let himpOp' : WLindenbaum → WLindenbaum → WLindenbaum :=
    Quotient.lift₂ (fun φ ψ ↦ wLindenbaumCongruence.toQuotient (φ.imp ψ))
      fun _ _ _ _ h₁ h₂ ↦ Congruence.toQuotient_eq_iff.mpr
        ((wLindenbaumCongruence_rel _ _).mpr
          (wBIHPrv.imp_congr ((wLindenbaumCongruence_rel _ _).mp h₁)
            ((wLindenbaumCongruence_rel _ _).mp h₂)))
  let sdiffOp' : WLindenbaum → WLindenbaum → WLindenbaum :=
    Quotient.lift₂ (fun φ ψ ↦ wLindenbaumCongruence.toQuotient (φ.excl ψ))
      fun _ _ _ _ h₁ h₂ ↦ Congruence.toQuotient_eq_iff.mpr
        ((wLindenbaumCongruence_rel _ _).mpr
          (wBIHPrv.empty_excl_congr ((wLindenbaumCongruence_rel _ _).mp h₁)
            ((wLindenbaumCongruence_rel _ _).mp h₂)))
  { le := leRel
    lt := fun a b ↦ leRel a b ∧ ¬ leRel b a
    lt_iff_le_not_ge := fun _ _ ↦ Iff.rfl
    le_refl := fun a ↦ by
      induction a using Congruence.induction_on with | h φ
      exact wBIHPrv.imp_refl ∅ φ
    le_trans := fun a b c hab hbc ↦ by
      induction a using Congruence.induction_on with | h φ
      induction b using Congruence.induction_on with | h ψ
      induction c using Congruence.induction_on with | h χ
      exact wBIHPrv.imp_trans hab hbc
    le_antisymm := fun a b hab hba ↦ by
      induction a using Congruence.induction_on with | h φ
      induction b using Congruence.induction_on with | h ψ
      exact Congruence.toQuotient_eq_iff.mpr
        ((wLindenbaumCongruence_rel _ _).mpr (wBIHPrv.and_intro hab hba))
    sup := supOp'
    le_sup_left := fun a b ↦ by
      induction a using Congruence.induction_on with | h φ
      induction b using Congruence.induction_on with | h ψ
      exact wBIHPrv.ax (.a3 φ ψ)
    le_sup_right := fun a b ↦ by
      induction a using Congruence.induction_on with | h φ
      induction b using Congruence.induction_on with | h ψ
      exact wBIHPrv.ax (.a4 φ ψ)
    sup_le := fun a b c hac hbc ↦ by
      induction a using Congruence.induction_on with | h φ
      induction b using Congruence.induction_on with | h ψ
      induction c using Congruence.induction_on with | h χ
      exact wBIHPrv.mp hbc (wBIHPrv.mp hac (wBIHPrv.ax (.a5 φ ψ χ)))
    inf := infOp'
    inf_le_left := fun a b ↦ by
      induction a using Congruence.induction_on with | h φ
      induction b using Congruence.induction_on with | h ψ
      exact wBIHPrv.ax (.a6 φ ψ)
    inf_le_right := fun a b ↦ by
      induction a using Congruence.induction_on with | h φ
      induction b using Congruence.induction_on with | h ψ
      exact wBIHPrv.ax (.a7 φ ψ)
    le_inf := fun a b c hab hac ↦ by
      induction a using Congruence.induction_on with | h φ
      induction b using Congruence.induction_on with | h ψ
      induction c using Congruence.induction_on with | h χ
      exact wBIHPrv.mp hac (wBIHPrv.mp hab (wBIHPrv.ax (.a8 ψ χ φ)))
    top := topOp'
    le_top := fun a ↦ by
      induction a using Congruence.induction_on with | h φ
      exact wBIHPrv.ax (.a10 φ)
    bot := botOp'
    bot_le := fun a ↦ by
      induction a using Congruence.induction_on with | h φ
      exact wBIHPrv.ax (.a9 φ)
    himp := himpOp'
    compl := fun a ↦ himpOp' a botOp'
    le_himp_iff := fun a b c ↦ by
      induction a using Congruence.induction_on with | h φ
      induction b using Congruence.induction_on with | h ψ
      induction c using Congruence.induction_on with | h χ
      change wBIHPrv ∅ (φ.imp (ψ.imp χ)) ↔ wBIHPrv ∅ ((φ.and ψ).imp χ)
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have h1 := wBIHPrv.imp_trans (wBIHPrv.ax (.a6 φ ψ)) h
        have h2 := wBIHPrv.mp h1 (wBIHPrv.ax (.a2 (φ.and ψ) ψ χ))
        exact wBIHPrv.mp (wBIHPrv.ax (.a7 φ ψ)) h2
      · have hcurry : wBIHPrv ∅ (((φ.and ψ).imp χ).imp (φ.imp (ψ.imp χ))) :=
          wBIHPrv.deduction <| wBIHPrv.deduction <| wBIHPrv.deduction <| wBIHPrv.mp
            (wBIHPrv.and_intro
              (wBIHPrv.el (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
              (wBIHPrv.el (Set.mem_insert _ _)))
            (wBIHPrv.el (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
        exact wBIHPrv.mp h hcurry
    himp_bot := fun _ ↦ rfl
    sdiff := sdiffOp'
    hnot := fun a ↦ sdiffOp' topOp' a
    sdiff_le_iff := fun a b c ↦ by
      induction a using Congruence.induction_on with | h φ
      induction b using Congruence.induction_on with | h ψ
      induction c using Congruence.induction_on with | h χ
      exact wBIHPrv_empty_excl_imp_iff φ ψ χ
    top_sdiff := fun _ ↦ rfl }

@[simp, grind =] theorem le_quotMk_iff {φ ψ : BiIntFormula} :
    wLindenbaumCongruence.toQuotient φ ≤ wLindenbaumCongruence.toQuotient ψ ↔
      wBIHPrv ∅ (φ.imp ψ) := by rfl

@[simp] theorem top_eq :
    (⊤ : WLindenbaum) = wLindenbaumCongruence.toQuotient BiIntFormula.top := by rfl

@[simp] theorem bot_eq :
    (⊥ : WLindenbaum) = wLindenbaumCongruence.toQuotient BiIntFormula.bot := by rfl

@[simp] theorem inf_quotMk (φ ψ : BiIntFormula) :
    wLindenbaumCongruence.toQuotient φ ⊓ wLindenbaumCongruence.toQuotient ψ =
      wLindenbaumCongruence.toQuotient (φ.and ψ) := by rfl

@[simp] theorem sup_quotMk (φ ψ : BiIntFormula) :
    wLindenbaumCongruence.toQuotient φ ⊔ wLindenbaumCongruence.toQuotient ψ =
      wLindenbaumCongruence.toQuotient (φ.or ψ) := by rfl

@[simp] theorem himp_quotMk (φ ψ : BiIntFormula) :
    wLindenbaumCongruence.toQuotient φ ⇨ wLindenbaumCongruence.toQuotient ψ =
      wLindenbaumCongruence.toQuotient (φ.imp ψ) := by rfl

@[simp] theorem sdiff_quotMk (φ ψ : BiIntFormula) :
    wLindenbaumCongruence.toQuotient φ \ wLindenbaumCongruence.toQuotient ψ =
      wLindenbaumCongruence.toQuotient (φ.excl ψ) := by rfl

/-- The `biIntLang.Structure` induced by `WLindenbaum.instBiheytingAlgebra` coincides with the
quotient `biIntLang.Structure` on `wLindenbaumCongruence.Quotient`. -/
theorem biIntStructure_eq :
    @biIntStructureOfBiheyting WLindenbaum instBiheytingAlgebra =
      wLindenbaumCongruence.instStructureQuotient := by
  apply Language.Structure.ext
  · funext n f q
    induction q using Congruence.induction_on_fin with | h xs
    cases f with
    | top =>
      change (⊤ : WLindenbaum) = _
      rw [top_eq, ← wFunMap_term_top xs]
      exact (Congruence.funMap_toQuotient wLindenbaumCongruence topOp xs).symm
    | bot =>
      change (⊥ : WLindenbaum) = _
      rw [bot_eq, ← wFunMap_term_bot xs]
      exact (Congruence.funMap_toQuotient wLindenbaumCongruence botOp xs).symm
    | and =>
      change wLindenbaumCongruence.toQuotient (xs 0) ⊓
          wLindenbaumCongruence.toQuotient (xs 1) = _
      rw [inf_quotMk, ← wFunMap_term_and xs]
      exact (Congruence.funMap_toQuotient wLindenbaumCongruence andOp xs).symm
    | or =>
      change wLindenbaumCongruence.toQuotient (xs 0) ⊔
          wLindenbaumCongruence.toQuotient (xs 1) = _
      rw [sup_quotMk, ← wFunMap_term_or xs]
      exact (Congruence.funMap_toQuotient wLindenbaumCongruence orOp xs).symm
    | imp =>
      change wLindenbaumCongruence.toQuotient (xs 0) ⇨
          wLindenbaumCongruence.toQuotient (xs 1) = _
      rw [himp_quotMk, ← wFunMap_term_imp xs]
      exact (Congruence.funMap_toQuotient wLindenbaumCongruence impOp xs).symm
    | excl =>
      change wLindenbaumCongruence.toQuotient (xs 0) \
          wLindenbaumCongruence.toQuotient (xs 1) = _
      rw [sdiff_quotMk, ← wFunMap_term_excl xs]
      exact (Congruence.funMap_toQuotient wLindenbaumCongruence exclOp xs).symm
  · funext _ r
    exact PEmpty.elim r

/-- Truth lemma for `WLindenbaum`: realizing `φ` under `p ↦ [p]` produces `[φ]`. -/
theorem eval_eq_quotMk (φ : BiIntFormula) :
    @Term.realize biIntLang WLindenbaum (biIntStructureOfBiheyting WLindenbaum) ℕ
      (fun p ↦ wLindenbaumCongruence.toQuotient (BiIntFormula.var p)) φ =
      wLindenbaumCongruence.toQuotient φ := by
  let _ : biIntLang.Structure WLindenbaum := biIntStructureOfBiheyting WLindenbaum
  induction φ using BiIntFormula.induction with
  | var p => rfl
  | top =>
    change @Term.realize biIntLang WLindenbaum (biIntStructureOfBiheyting WLindenbaum)
      ℕ _ BiIntFormula.top = _
    rw [BiIntFormula.realize_top, top_eq]
  | bot =>
    change @Term.realize biIntLang WLindenbaum (biIntStructureOfBiheyting WLindenbaum)
      ℕ _ BiIntFormula.bot = _
    rw [BiIntFormula.realize_bot, bot_eq]
  | and φ ψ ih₁ ih₂ =>
    rw [BiIntFormula.realize_and, ih₁, ih₂, inf_quotMk]
  | or φ ψ ih₁ ih₂ =>
    rw [BiIntFormula.realize_or, ih₁, ih₂, sup_quotMk]
  | imp φ ψ ih₁ ih₂ =>
    rw [BiIntFormula.realize_imp, ih₁, ih₂, himp_quotMk]
  | excl φ ψ ih₁ ih₂ =>
    rw [BiIntFormula.realize_excl, ih₁, ih₂, sdiff_quotMk]

/-- The bundled quotient structure `WLindenbaum` belongs to `biHeytingClass.{0}`. -/
theorem mem_biHeytingClass :
    Bundled.of (c := biIntLang.Structure) WLindenbaum ∈ biHeytingClass.{0} :=
  mem_biHeytingClass_iff.mpr ⟨instBiheytingAlgebra, biIntStructure_eq⟩

/-- The universe-lifted weak Lindenbaum–Tarski algebra `ULift.{w} WLindenbaum` belongs to
`biHeytingClass.{w}`. -/
theorem ulift_mem_biHeytingClass :
    Bundled.of (c := biIntLang.Structure) (ULift.{w} WLindenbaum) ∈ biHeytingClass.{w} := by
  let e := FirstOrder.Language.Equiv.ulift biIntLang WLindenbaum
  let inst : BiheytingAlgebra (ULift.{w} WLindenbaum) := e.toEquiv.biheytingAlgebra
  refine mem_biHeytingClass_iff.mpr ⟨inst, ?_⟩
  apply Language.Structure.ext
  · funext n f x
    cases f with
    | top =>
      rw [← (funext finZeroElim : default = x)]
      apply ULift.ext
      have h1 : @Structure.funMap biIntLang WLindenbaum
          wLindenbaumCongruence.instStructureQuotient 0 topOp
          (ULift.down ∘ (default : Fin 0 → ULift.{w} WLindenbaum)) = (⊤ : WLindenbaum) := by
        rw [← biIntStructure_eq]
        rfl
      change (⊤ : WLindenbaum) = _
      exact h1.symm
    | bot =>
      rw [← (funext finZeroElim : default = x)]
      apply ULift.ext
      have h1 : @Structure.funMap biIntLang WLindenbaum
          wLindenbaumCongruence.instStructureQuotient 0 botOp
          (ULift.down ∘ (default : Fin 0 → ULift.{w} WLindenbaum)) = (⊥ : WLindenbaum) := by
        rw [← biIntStructure_eq]
        rfl
      change (⊥ : WLindenbaum) = _
      exact h1.symm
    | and =>
      rw [← (funext (Fin.cases rfl (Fin.cases rfl finZeroElim)) : ![x 0, x 1] = x)]
      apply ULift.ext
      have h1 : @Structure.funMap biIntLang WLindenbaum
          wLindenbaumCongruence.instStructureQuotient 2 andOp (ULift.down ∘ ![x 0, x 1]) =
          (x 0).down ⊓ (x 1).down := by
        rw [← biIntStructure_eq]
        rfl
      change (x 0).down ⊓ (x 1).down = _
      exact h1.symm
    | or =>
      rw [← (funext (Fin.cases rfl (Fin.cases rfl finZeroElim)) : ![x 0, x 1] = x)]
      apply ULift.ext
      have h1 : @Structure.funMap biIntLang WLindenbaum
          wLindenbaumCongruence.instStructureQuotient 2 orOp (ULift.down ∘ ![x 0, x 1]) =
          (x 0).down ⊔ (x 1).down := by
        rw [← biIntStructure_eq]
        rfl
      change (x 0).down ⊔ (x 1).down = _
      exact h1.symm
    | imp =>
      rw [← (funext (Fin.cases rfl (Fin.cases rfl finZeroElim)) : ![x 0, x 1] = x)]
      apply ULift.ext
      have h1 : @Structure.funMap biIntLang WLindenbaum
          wLindenbaumCongruence.instStructureQuotient 2 impOp (ULift.down ∘ ![x 0, x 1]) =
          (x 0).down ⇨ (x 1).down := by
        rw [← biIntStructure_eq]
        rfl
      change (x 0).down ⇨ (x 1).down = _
      exact h1.symm
    | excl =>
      rw [← (funext (Fin.cases rfl (Fin.cases rfl finZeroElim)) : ![x 0, x 1] = x)]
      apply ULift.ext
      have h1 : @Structure.funMap biIntLang WLindenbaum
          wLindenbaumCongruence.instStructureQuotient 2 exclOp (ULift.down ∘ ![x 0, x 1]) =
          (x 0).down \ (x 1).down := by
        rw [← biIntStructure_eq]
        rfl
      change (x 0).down \ (x 1).down = _
      exact h1.symm
  · funext _ r
    exact PEmpty.elim r

end WLindenbaum

end WeakLindenbaum

/-! ### 4. Soundness and Completeness of `wBIL` via Degrees of Truth -/

section DegreesOfTruthCompleteness

/-- Soundness of `wBIHPrv` with respect to preservation of degrees of truth over
`biHeytingClass.{w}`. -/
theorem wBIHPrv.preservesDegTruth {Γ : Set BiIntFormula} {φ : BiIntFormula}
    (h : wBIHPrv Γ φ) : preservesDegTruth biHeytingClass.{w} Γ φ := by
  classical
  rw [preservesDegTruth_biHeytingClass_iff]
  induction h with
  | ax hax =>
    refine ⟨∅, by simp, fun {A} _ v a _ ↦ ?_⟩
    rw [BiIntFormula.realize_biIntAxiom_eq_top hax v]
    exact le_top
  | el hel =>
    exact ⟨{_}, by simpa using hel, fun v a ha ↦ ha _ (Finset.mem_singleton_self _)⟩
  | mp _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨Γ₁, hΓ₁, hsem₁⟩
    rcases ih₂ with ⟨Γ₂, hΓ₂, hsem₂⟩
    refine ⟨Γ₁ ∪ Γ₂, ?_, fun {A} _ v a ha ↦ ?_⟩
    · simp only [Finset.coe_union]
      exact Set.union_subset hΓ₁ hΓ₂
    · have h1 := hsem₁ v a fun γ hγ ↦ ha γ (Finset.mem_union_left Γ₂ hγ)
      have h2 := hsem₂ v a fun γ hγ ↦ ha γ (Finset.mem_union_right Γ₁ hγ)
      rw [BiIntFormula.realize_imp] at h2
      exact (le_inf le_rfl h1).trans (le_himp_iff.mp h2)
  | wDN hw =>
    refine ⟨∅, by simp, fun {A} inst v a _ ↦ ?_⟩
    let _ : BiheytingAlgebra A := inst
    let _ : biIntLang.Structure A := biIntStructureOfBiheyting A
    have hs : sBIHPrv ∅ _ := (wBIHPrv.wDN hw).to_sBIHPrv
    have hA : Bundled.of (c := biIntLang.Structure) A ∈ biHeytingClass.{w} :=
      mem_biHeytingClass_iff.mpr ⟨inst, rfl⟩
    have heq := (sBIHPrv.eqConseq_biHeytingClass hs)
      (Bundled.of (c := biIntLang.Structure) A) hA v (fun _ ⟨_, hm, _⟩ ↦ False.elim hm)
    dsimp only at heq
    change Term.realize (L := biIntLang) (M := A) v _ =
      Term.realize (L := biIntLang) (M := A) v BiIntFormula.top at heq
    rw [BiIntFormula.realize_top] at heq
    rw [heq]
    exact le_top

private lemma algLe_ulift_iff_wlindenbaum (x y : ULift.{w} WLindenbaum) :
    algLe (Bundled.of (c := biIntLang.Structure) (ULift.{w} WLindenbaum)) x y ↔
      x.down ≤ y.down := by
  let iso : ULift.{w} WLindenbaum ≃[biIntLang] WLindenbaum :=
    FirstOrder.Language.Equiv.ulift biIntLang WLindenbaum
  rw [algLe_iff, ← iso.injective.eq_iff, iso.map_fun]
  have hcomp : (iso ∘ ![x, y]) = ![x.down, y.down] := by
    funext i
    fin_cases i <;> rfl
  rw [hcomp]
  change x.down =
      @Structure.funMap biIntLang WLindenbaum wLindenbaumCongruence.instStructureQuotient
        2 andOp ![x.down, y.down] ↔ x.down ≤ y.down
  rw [← WLindenbaum.biIntStructure_eq]
  change x.down = x.down ⊓ y.down ↔ x.down ≤ y.down
  rw [eq_comm, inf_eq_left]

private lemma wBIHPrv_conjList_imp_of_mem {l : List BiIntFormula} {γ : BiIntFormula}
    (hγ : γ ∈ l) : wBIHPrv ∅ ((BiIntFormula.conjList l).imp γ) :=
  wBIHPrv.deduction ((wBIHPrv.conjList_iff.mp (wBIHPrv.el (Set.mem_insert _ _))) γ hγ)

/-- Completeness of `wBIHPrv` with respect to preservation of degrees of truth over
`biHeytingClass.{w}`. -/
theorem preservesDegTruth.wBIHPrv {Γ : Set BiIntFormula} {φ : BiIntFormula}
    (h : preservesDegTruth biHeytingClass.{w} Γ φ) : wBIHPrv Γ φ := by
  rw [preservesDegTruth_iff] at h
  rcases h with ⟨Γ', hΓ', hsem⟩
  let LU : Bundled.{w} biIntLang.Structure :=
    Bundled.of (c := biIntLang.Structure) (ULift.{w} WLindenbaum)
  let v₀ : ℕ → LU := fun p ↦ ULift.up (wLindenbaumCongruence.toQuotient (BiIntFormula.var p))
  let iso : ULift.{w} WLindenbaum ≃[biIntLang] WLindenbaum :=
    FirstOrder.Language.Equiv.ulift biIntLang WLindenbaum
  have hv₀ : ∀ ψ : BiIntFormula,
      iso (ψ.realize v₀) = wLindenbaumCongruence.toQuotient ψ := fun ψ ↦ by
    rw [← HomClass.realize_term iso]
    have hcomp : iso ∘ v₀ = fun p ↦ wLindenbaumCongruence.toQuotient (BiIntFormula.var p) := rfl
    rw [hcomp]
    have hreal : @Term.realize biIntLang WLindenbaum
          wLindenbaumCongruence.instStructureQuotient ℕ
          (fun p ↦ wLindenbaumCongruence.toQuotient (BiIntFormula.var p)) ψ =
        wLindenbaumCongruence.toQuotient ψ := by
      rw [← WLindenbaum.biIntStructure_eq]
      exact WLindenbaum.eval_eq_quotMk ψ
    exact hreal
  let a₀ : LU := ULift.up (wLindenbaumCongruence.toQuotient (BiIntFormula.conjList Γ'.toList))
  have hle : algLe LU a₀ (φ.realize v₀) := by
    refine hsem LU WLindenbaum.ulift_mem_biHeytingClass.{w} v₀ a₀ fun γ hγ ↦ ?_
    rw [algLe_ulift_iff_wlindenbaum]
    change wLindenbaumCongruence.toQuotient (BiIntFormula.conjList Γ'.toList) ≤ iso (γ.realize v₀)
    rw [hv₀ γ, WLindenbaum.le_quotMk_iff]
    exact wBIHPrv_conjList_imp_of_mem (Finset.mem_toList.mpr hγ)
  rw [algLe_ulift_iff_wlindenbaum] at hle
  change wLindenbaumCongruence.toQuotient (BiIntFormula.conjList Γ'.toList) ≤
    iso (φ.realize v₀) at hle
  rw [hv₀ φ, WLindenbaum.le_quotMk_iff] at hle
  have hdet := (wBIHPrv.conjList_union_iff (Γ := ∅) (l := Γ'.toList) (φ := φ)).mpr
    (wBIHPrv.detachment hle)
  refine hdet.mono ?_
  rintro ψ (hfalse | hmem)
  · exact False.elim hfalse
  · exact hΓ' (Finset.mem_toList.mp hmem)

/-- Characterization of `wBIHPrv` as preservation of degrees of truth over `biHeytingClass.{w}`. -/
theorem wBIHPrv_iff_preservesDegTruth (Γ : Set BiIntFormula) (φ : BiIntFormula) :
    wBIHPrv Γ φ ↔ preservesDegTruth biHeytingClass.{w} Γ φ :=
  ⟨wBIHPrv.preservesDegTruth, preservesDegTruth.wBIHPrv⟩

/-- `wBIL` is the logic preserving degrees of truth over `biHeytingClass.{w}`. -/
theorem wBIL_entails_iff_biIntPresDegTruth (Γ : Set BiIntFormula) (φ : BiIntFormula) :
    wBIL.entails Γ φ ↔ biIntPresDegTruth.{w}.entails Γ φ := by
  rw [wBIL_entails_iff, biIntPresDegTruth_entails_iff]
  exact wBIHPrv_iff_preservesDegTruth Γ φ

end DegreesOfTruthCompleteness

/-! ### 5. Separation Counterexample for Truth Preservation vs `wBIL` -/

section ErratumCounterexample

/-- `{p₀}` truth-preserves `(¬~ p₀)` over `biHeytingClass.{w}` (since `sBIL` has `(sDN)`). -/
theorem preservesTruth_var0_dn :
    preservesTruth biHeytingClass.{w} {BiIntFormula.var 0} (BiIntFormula.var 0).dn :=
  (sBIHPrv_iff_preservesTruth {BiIntFormula.var 0} (BiIntFormula.var 0).dn).mp
    (sBIHPrv.sDN (sBIHPrv.el (Set.mem_singleton _)))

/-- A two-world Kripke model `0 ≤ 1` where `p₀` holds only at `1` witnesses `{p₀} ⊬_{wBIH} ¬~p₀`. -/
theorem not_wBIHPrv_var0_dn :
    ¬ wBIHPrv {BiIntFormula.var 0} (BiIntFormula.var 0).dn := by
  intro hprv
  let M : KripkeModel.{0} :=
    { World := Fin 2
      val p := ⟨{w : Fin 2 | p = 0 ∧ w = 1}, fun u v huv hu ↦ by
        refine ⟨hu.1, ?_⟩
        fin_cases u <;> fin_cases v <;> simp_all⟩ }
  have hloc := hprv.locConseq M (1 : Fin 2) fun γ hγ ↦ by
    rw [Set.mem_singleton_iff.mp hγ]
    change (1 : Fin 2) ∈ M.val 0
    exact ⟨rfl, rfl⟩
  rw [KripkeModel.forces_dn] at hloc
  have hzero := hloc (1 : Fin 2) (0 : Fin 2) le_rfl (by decide)
  change (0 : Fin 2) ∈ M.val 0 at hzero
  exact Fin.zero_ne_one hzero.2

/-- `wBIL` is strictly weaker than the logic preserving truth over `biHeytingClass.{w}`
(refuting a literal reading of the printed preservation theorem statement without
`"degrees of"`). -/
theorem wBIL_ne_biIntPresTruth :
    ¬ (∀ Γ φ, wBIL.entails Γ φ ↔ biIntPresTruth.{w}.entails Γ φ) := by
  intro h
  exact not_wBIHPrv_var0_dn ((wBIL_entails_iff _ _).mp
    ((h {BiIntFormula.var 0} (BiIntFormula.var 0).dn).mpr preservesTruth_var0_dn))

end ErratumCounterexample

end Papers.arxiv_2503_17159
