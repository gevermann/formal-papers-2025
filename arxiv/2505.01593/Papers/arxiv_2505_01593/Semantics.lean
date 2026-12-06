module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Barroso-Nascimento, Maria Osório,
   "Bilateral base-extension semantics", arXiv:2505.01593, https://arxiv.org/abs/2505.01593v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_01593.Base

/-!
# Bilateral Base-Extension Semantics and Soundness

Bilateral base-extension semantics for the bilateral bi-intuitionistic logic $\mathsf{2Int}$:
base-relative proof and refutation support, material entailment in a base, logical entailment and
validity across all bases, basic structural lemmata (atomic support equivalence, base
monotonicity, generalized disjunction/conjunction elimination, and ex falso for both polarities),
and soundness of $\mathsf{N2Int}^*$ and $\mathsf{N2Int}$.

## Main declarations

- `Papers.arxiv_2505_01593.baseSupports`, `baseSupports_def`: proof and refutation support
  $\Vdash^s_{\mathcal{B}} \varphi$ defined by structural recursion on formulas, together with
  clause lemmas for every polarity and connective.
- `Papers.arxiv_2505_01593.baseEntails`, `baseEntails_def`, `baseEntails_iff`: material
  bilateral entailment $\Gamma; \Delta \Vdash^s_{\mathcal{B}} \chi$ in a base $\mathcal{B}$.
- `Papers.arxiv_2505_01593.besEntails`, `Papers.arxiv_2505_01593.besValid`,
  `besValid_iff_forall_baseSupports`: logical bilateral entailment $\Gamma; \Delta \Vdash^s \chi$
  and validity $\Vdash^s \varphi$ across all bases.
- `Papers.arxiv_2505_01593.baseEntails_atom_iff_atomicDerives`: equivalence of atomic material
  entailment with atomic derivability.
- `Papers.arxiv_2505_01593.baseSupports_mono`, `Papers.arxiv_2505_01593.baseEntails_mono`,
  `Papers.arxiv_2505_01593.baseEntails_empty_iff`: monotonicity under base extensions and
  empty-context reduction.
- `Papers.arxiv_2505_01593.or_elim_baseSupports`,
  `Papers.arxiv_2505_01593.and_elim_neg_baseSupports`,
  `Papers.arxiv_2505_01593.bot_pos_exfalso`, `Papers.arxiv_2505_01593.top_neg_exfalso`:
  generalized disjunction elimination, generalized negative conjunction elimination, and bilateral
  ex falso lemmata.
- `Papers.arxiv_2505_01593.besSoundness`,
  `Papers.arxiv_2505_01593.nd2IntDerives_besSoundness`: soundness of $\mathsf{N2Int}^*$ and
  $\mathsf{N2Int}$ with respect to bilateral base-extension semantics.
- `Papers.arxiv_2505_01593.not_baseSupports_empty_pos_bot`,
  `Papers.arxiv_2505_01593.not_baseSupports_empty_neg_top`,
  `Papers.arxiv_2505_01593.not_besValid_pos_bot`,
  `Papers.arxiv_2505_01593.not_besValid_neg_top`: non-triviality witnesses on the empty base.

## Source correspondence

- `sn-article.tex` §2.1 (Definition 17, `sn-article.tex:1337–1435`):
  `baseSupports`, `baseEntails`, `besEntails`, `besValid`, `baseEntails_empty_iff`,
  `baseSupports_pos_imp_iff_baseEntails`, `baseSupports_neg_coimp_iff_baseEntails`,
  `baseSupports_pos_or_iff_baseEntails`, `baseSupports_neg_and_iff_baseEntails`.
- `sn-article.tex` §2.2 ("Basic lemmata"):
  - Lemma 1 (`sn-article.tex:1451`): `baseEntails_atom_iff_atomicDerives`.
  - Lemma 2 (`sn-article.tex:1474`, Monotonicity): `baseSupports_mono`, `baseEntails_mono`.
  - Lemma 3 (`sn-article.tex:1554`): `or_elim_baseSupports`.
  - Lemma 4 (`sn-article.tex:1624`): `and_elim_neg_baseSupports`.
  - Lemma 5 (`sn-article.tex:1639`): `bot_pos_exfalso`.
  - Lemma 6 (`sn-article.tex:1689`): `top_neg_exfalso`.
- `sn-article.tex` §2.4 ("Soundness", Theorem 3, `sn-article.tex:1919`):
  `besSoundness`, `nd2IntDerives_besSoundness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_01593

universe u

/-! ### Bilateral Base-Extension Support -/

section BaseSupports

/-- Bilateral base-extension support $\Vdash^s_{\mathcal{B}} \varphi$: proof support (`s = .pos`)
and refutation support (`s = .neg`) of a formula `φ` in a bilateral atomic base `B`. -/
def baseSupports {At : Type u} : (B : Base At) → Sign → Formula At → Prop
  | B, .pos, .atom p => AtomicDerives B .pos ∅ ∅ p
  | B, .neg, .atom p => AtomicDerives B .neg ∅ ∅ p
  | B, .pos, .bot => ∀ p : At, AtomicDerives B .pos ∅ ∅ p ∧ AtomicDerives B .neg ∅ ∅ p
  | _, .neg, .bot => True
  | _, .pos, .top => True
  | B, .neg, .top => ∀ p : At, AtomicDerives B .pos ∅ ∅ p ∧ AtomicDerives B .neg ∅ ∅ p
  | B, .pos, .and φ ψ => baseSupports B .pos φ ∧ baseSupports B .pos ψ
  | B, .neg, .and φ ψ =>
      ∀ C : Base At, B ⊆ C → ∀ p : At,
        ((∀ D : Base At, C ⊆ D → baseSupports D .neg φ → AtomicDerives D .pos ∅ ∅ p) →
          (∀ D : Base At, C ⊆ D → baseSupports D .neg ψ → AtomicDerives D .pos ∅ ∅ p) →
          AtomicDerives C .pos ∅ ∅ p) ∧
        ((∀ D : Base At, C ⊆ D → baseSupports D .neg φ → AtomicDerives D .neg ∅ ∅ p) →
          (∀ D : Base At, C ⊆ D → baseSupports D .neg ψ → AtomicDerives D .neg ∅ ∅ p) →
          AtomicDerives C .neg ∅ ∅ p)
  | B, .pos, .or φ ψ =>
      ∀ C : Base At, B ⊆ C → ∀ p : At,
        ((∀ D : Base At, C ⊆ D → baseSupports D .pos φ → AtomicDerives D .pos ∅ ∅ p) →
          (∀ D : Base At, C ⊆ D → baseSupports D .pos ψ → AtomicDerives D .pos ∅ ∅ p) →
          AtomicDerives C .pos ∅ ∅ p) ∧
        ((∀ D : Base At, C ⊆ D → baseSupports D .pos φ → AtomicDerives D .neg ∅ ∅ p) →
          (∀ D : Base At, C ⊆ D → baseSupports D .pos ψ → AtomicDerives D .neg ∅ ∅ p) →
          AtomicDerives C .neg ∅ ∅ p)
  | B, .neg, .or φ ψ => baseSupports B .neg φ ∧ baseSupports B .neg ψ
  | B, .pos, .imp φ ψ => ∀ C : Base At, B ⊆ C → baseSupports C .pos φ → baseSupports C .pos ψ
  | B, .neg, .imp φ ψ => baseSupports B .pos φ ∧ baseSupports B .neg ψ
  | B, .pos, .coimp φ ψ => baseSupports B .pos φ ∧ baseSupports B .neg ψ
  | B, .neg, .coimp φ ψ => ∀ C : Base At, B ⊆ C → baseSupports C .neg ψ → baseSupports C .neg φ

/-- Definitional unfolding of `baseSupports`. -/
lemma baseSupports_def {At : Type u} (B : Base At) (s : Sign) (φ : Formula At) :
    baseSupports B s φ = match s, φ with
      | .pos, .atom p => AtomicDerives B .pos ∅ ∅ p
      | .neg, .atom p => AtomicDerives B .neg ∅ ∅ p
      | .pos, .bot => ∀ p : At, baseSupports B .pos (.atom p) ∧ baseSupports B .neg (.atom p)
      | .neg, .bot => True
      | .pos, .top => True
      | .neg, .top => ∀ p : At, baseSupports B .pos (.atom p) ∧ baseSupports B .neg (.atom p)
      | .pos, .and φ ψ => baseSupports B .pos φ ∧ baseSupports B .pos ψ
      | .neg, .and φ ψ =>
          ∀ C : Base At, B ⊆ C → ∀ p : At,
            ((∀ D : Base At, C ⊆ D → baseSupports D .neg φ → baseSupports D .pos (.atom p)) →
              (∀ D : Base At, C ⊆ D → baseSupports D .neg ψ → baseSupports D .pos (.atom p)) →
              baseSupports C .pos (.atom p)) ∧
            ((∀ D : Base At, C ⊆ D → baseSupports D .neg φ → baseSupports D .neg (.atom p)) →
              (∀ D : Base At, C ⊆ D → baseSupports D .neg ψ → baseSupports D .neg (.atom p)) →
              baseSupports C .neg (.atom p))
      | .pos, .or φ ψ =>
          ∀ C : Base At, B ⊆ C → ∀ p : At,
            ((∀ D : Base At, C ⊆ D → baseSupports D .pos φ → baseSupports D .pos (.atom p)) →
              (∀ D : Base At, C ⊆ D → baseSupports D .pos ψ → baseSupports D .pos (.atom p)) →
              baseSupports C .pos (.atom p)) ∧
            ((∀ D : Base At, C ⊆ D → baseSupports D .pos φ → baseSupports D .neg (.atom p)) →
              (∀ D : Base At, C ⊆ D → baseSupports D .pos ψ → baseSupports D .neg (.atom p)) →
              baseSupports C .neg (.atom p))
      | .neg, .or φ ψ => baseSupports B .neg φ ∧ baseSupports B .neg ψ
      | .pos, .imp φ ψ => ∀ C : Base At, B ⊆ C → baseSupports C .pos φ → baseSupports C .pos ψ
      | .neg, .imp φ ψ => baseSupports B .pos φ ∧ baseSupports B .neg ψ
      | .pos, .coimp φ ψ => baseSupports B .pos φ ∧ baseSupports B .neg ψ
      | .neg, .coimp φ ψ =>
          ∀ C : Base At, B ⊆ C → baseSupports C .neg ψ → baseSupports C .neg φ := by
  cases s <;> cases φ <;> rfl

section BaseSupportsSimp

variable {At : Type u} (B : Base At)

/-- Positive support of an atomic formula `atom p`. -/
@[simp, grind =] lemma baseSupports_pos_atom (p : At) :
    baseSupports B .pos (.atom p) ↔ AtomicDerives B .pos ∅ ∅ p := Iff.rfl

/-- Negative support of an atomic formula `atom p`. -/
@[simp, grind =] lemma baseSupports_neg_atom (p : At) :
    baseSupports B .neg (.atom p) ↔ AtomicDerives B .neg ∅ ∅ p := Iff.rfl

/-- Positive support of falsum `bot`. -/
@[simp, grind =] lemma baseSupports_pos_bot :
    baseSupports B .pos .bot ↔
      ∀ p : At, baseSupports B .pos (.atom p) ∧ baseSupports B .neg (.atom p) := Iff.rfl

/-- Negative support of falsum `bot` holds in every base. -/
@[simp, grind =] lemma baseSupports_neg_bot :
    baseSupports B .neg .bot ↔ True := Iff.rfl

/-- Positive support of verum `top` holds in every base. -/
@[simp, grind =] lemma baseSupports_pos_top :
    baseSupports B .pos .top ↔ True := Iff.rfl

/-- Negative support of verum `top`. -/
@[simp, grind =] lemma baseSupports_neg_top :
    baseSupports B .neg .top ↔
      ∀ p : At, baseSupports B .pos (.atom p) ∧ baseSupports B .neg (.atom p) := Iff.rfl

/-- Positive support of a conjunction `φ.and ψ`. -/
@[simp, grind =] lemma baseSupports_pos_and (φ ψ : Formula At) :
    baseSupports B .pos (φ.and ψ) ↔ baseSupports B .pos φ ∧ baseSupports B .pos ψ := Iff.rfl

/-- Negative support of a conjunction `φ.and ψ`. -/
@[simp, grind =] lemma baseSupports_neg_and (φ ψ : Formula At) :
    baseSupports B .neg (φ.and ψ) ↔
      ∀ C : Base At, B ⊆ C → ∀ p : At,
        ((∀ D : Base At, C ⊆ D → baseSupports D .neg φ → baseSupports D .pos (.atom p)) →
          (∀ D : Base At, C ⊆ D → baseSupports D .neg ψ → baseSupports D .pos (.atom p)) →
          baseSupports C .pos (.atom p)) ∧
        ((∀ D : Base At, C ⊆ D → baseSupports D .neg φ → baseSupports D .neg (.atom p)) →
          (∀ D : Base At, C ⊆ D → baseSupports D .neg ψ → baseSupports D .neg (.atom p)) →
          baseSupports C .neg (.atom p)) := Iff.rfl

/-- Positive support of a disjunction `φ.or ψ`. -/
@[simp, grind =] lemma baseSupports_pos_or (φ ψ : Formula At) :
    baseSupports B .pos (φ.or ψ) ↔
      ∀ C : Base At, B ⊆ C → ∀ p : At,
        ((∀ D : Base At, C ⊆ D → baseSupports D .pos φ → baseSupports D .pos (.atom p)) →
          (∀ D : Base At, C ⊆ D → baseSupports D .pos ψ → baseSupports D .pos (.atom p)) →
          baseSupports C .pos (.atom p)) ∧
        ((∀ D : Base At, C ⊆ D → baseSupports D .pos φ → baseSupports D .neg (.atom p)) →
          (∀ D : Base At, C ⊆ D → baseSupports D .pos ψ → baseSupports D .neg (.atom p)) →
          baseSupports C .neg (.atom p)) := Iff.rfl

/-- Negative support of a disjunction `φ.or ψ`. -/
@[simp, grind =] lemma baseSupports_neg_or (φ ψ : Formula At) :
    baseSupports B .neg (φ.or ψ) ↔ baseSupports B .neg φ ∧ baseSupports B .neg ψ := Iff.rfl

/-- Positive support of an implication `φ.imp ψ`. -/
@[simp, grind =] lemma baseSupports_pos_imp (φ ψ : Formula At) :
    baseSupports B .pos (φ.imp ψ) ↔
      ∀ C : Base At, B ⊆ C → baseSupports C .pos φ → baseSupports C .pos ψ := Iff.rfl

/-- Negative support of an implication `φ.imp ψ`. -/
@[simp, grind =] lemma baseSupports_neg_imp (φ ψ : Formula At) :
    baseSupports B .neg (φ.imp ψ) ↔ baseSupports B .pos φ ∧ baseSupports B .neg ψ := Iff.rfl

/-- Positive support of a co-implication `φ.coimp ψ`. -/
@[simp, grind =] lemma baseSupports_pos_coimp (φ ψ : Formula At) :
    baseSupports B .pos (φ.coimp ψ) ↔ baseSupports B .pos φ ∧ baseSupports B .neg ψ := Iff.rfl

/-- Negative support of a co-implication `φ.coimp ψ`. -/
@[simp, grind =] lemma baseSupports_neg_coimp (φ ψ : Formula At) :
    baseSupports B .neg (φ.coimp ψ) ↔
      ∀ C : Base At, B ⊆ C → baseSupports C .neg ψ → baseSupports C .neg φ := Iff.rfl

/-- Positive support of syntactic negation `φ.neg`. -/
@[simp, grind =] lemma baseSupports_pos_neg (φ : Formula At) :
    baseSupports B .pos φ.neg ↔
      ∀ C : Base At, B ⊆ C → baseSupports C .pos φ → baseSupports C .pos .bot := by
  rw [Formula.neg_def, baseSupports_pos_imp]

/-- Negative support of syntactic negation `φ.neg` coincides with positive support of `φ`. -/
@[simp, grind =] lemma baseSupports_neg_neg (φ : Formula At) :
    baseSupports B .neg φ.neg ↔ baseSupports B .pos φ := by
  rw [Formula.neg_def, baseSupports_neg_imp, baseSupports_neg_bot, and_true]

/-- Positive support of co-negation `φ.coneg` coincides with negative support of `φ`. -/
@[simp, grind =] lemma baseSupports_pos_coneg (φ : Formula At) :
    baseSupports B .pos φ.coneg ↔ baseSupports B .neg φ := by
  rw [Formula.coneg_def, baseSupports_pos_coimp, baseSupports_pos_top, true_and]

/-- Negative support of co-negation `φ.coneg`. -/
@[simp, grind =] lemma baseSupports_neg_coneg (φ : Formula At) :
    baseSupports B .neg φ.coneg ↔
      ∀ C : Base At, B ⊆ C → baseSupports C .neg φ → baseSupports C .neg .top := by
  rw [Formula.coneg_def, baseSupports_neg_coimp]

/-- Sign-generic characterization of atomic base support. -/
lemma baseSupports_atom_iff (s : Sign) (p : At) :
    baseSupports B s (.atom p) ↔ AtomicDerives B s ∅ ∅ p := by
  cases s <;> simp

end BaseSupportsSimp

end BaseSupports

/-! ### Material Entailment in a Base, Logical Entailment, and Validity -/

section Entailment

/-- Material bilateral entailment $\Gamma; \Delta \Vdash^s_{\mathcal{B}} \chi$ in a base `B`. -/
def baseEntails {At : Type u} (B : Base At) (s : Sign)
    (Γ Δ : Set (Formula At)) (χ : Formula At) : Prop :=
  ∀ C : Base At, B ⊆ C →
    (∀ φ ∈ Γ, baseSupports C .pos φ) →
    (∀ ψ ∈ Δ, baseSupports C .neg ψ) →
    baseSupports C s χ

/-- Definitional unfolding of `baseEntails`. -/
lemma baseEntails_def {At : Type u} (B : Base At) (s : Sign)
    (Γ Δ : Set (Formula At)) (χ : Formula At) :
    baseEntails B s Γ Δ χ =
      ∀ C : Base At, B ⊆ C →
        (∀ φ ∈ Γ, baseSupports C .pos φ) →
        (∀ ψ ∈ Δ, baseSupports C .neg ψ) →
        baseSupports C s χ := by rfl

/-- Characterization of `baseEntails`. -/
@[simp, grind =] lemma baseEntails_iff {At : Type u} {B : Base At} {s : Sign}
    {Γ Δ : Set (Formula At)} {χ : Formula At} :
    baseEntails B s Γ Δ χ ↔
      ∀ C : Base At, B ⊆ C →
        (∀ φ ∈ Γ, baseSupports C .pos φ) →
        (∀ ψ ∈ Δ, baseSupports C .neg ψ) →
        baseSupports C s χ := Iff.rfl

/-- Positive implication clause expressed in terms of `baseEntails`. -/
theorem baseSupports_pos_imp_iff_baseEntails {At : Type u} (B : Base At) (φ ψ : Formula At) :
    baseSupports B .pos (φ.imp ψ) ↔ baseEntails B .pos {φ} ∅ ψ := by
  rw [baseSupports_pos_imp, baseEntails_iff]
  simp

/-- Negative co-implication clause expressed in terms of `baseEntails`. -/
theorem baseSupports_neg_coimp_iff_baseEntails {At : Type u} (B : Base At) (φ ψ : Formula At) :
    baseSupports B .neg (φ.coimp ψ) ↔ baseEntails B .neg ∅ {ψ} φ := by
  rw [baseSupports_neg_coimp, baseEntails_iff]
  simp

/-- Positive disjunction clause expressed in terms of `baseEntails`. -/
theorem baseSupports_pos_or_iff_baseEntails {At : Type u} (B : Base At) (φ ψ : Formula At) :
    baseSupports B .pos (φ.or ψ) ↔
      ∀ C : Base At, B ⊆ C → ∀ p : At,
        (baseEntails C .pos {φ} ∅ (.atom p) → baseEntails C .pos {ψ} ∅ (.atom p) →
          baseSupports C .pos (.atom p)) ∧
        (baseEntails C .neg {φ} ∅ (.atom p) → baseEntails C .neg {ψ} ∅ (.atom p) →
          baseSupports C .neg (.atom p)) := by
  rw [baseSupports_pos_or]
  simp [baseEntails_iff]

/-- Negative conjunction clause expressed in terms of `baseEntails`. -/
theorem baseSupports_neg_and_iff_baseEntails {At : Type u} (B : Base At) (φ ψ : Formula At) :
    baseSupports B .neg (φ.and ψ) ↔
      ∀ C : Base At, B ⊆ C → ∀ p : At,
        (baseEntails C .pos ∅ {φ} (.atom p) → baseEntails C .pos ∅ {ψ} (.atom p) →
          baseSupports C .pos (.atom p)) ∧
        (baseEntails C .neg ∅ {φ} (.atom p) → baseEntails C .neg ∅ {ψ} (.atom p) →
          baseSupports C .neg (.atom p)) := by
  rw [baseSupports_neg_and]
  simp [baseEntails_iff]

/-- Bilateral logical entailment $\Gamma; \Delta \Vdash^s \chi$ across all atomic bases. -/
def besEntails {At : Type u} (s : Sign) (Γ Δ : Set (Formula At)) (χ : Formula At) : Prop :=
  ∀ B : Base At, baseEntails B s Γ Δ χ

/-- Definitional unfolding of `besEntails`. -/
lemma besEntails_def {At : Type u} (s : Sign) (Γ Δ : Set (Formula At)) (χ : Formula At) :
    besEntails s Γ Δ χ = ∀ B : Base At, baseEntails B s Γ Δ χ := by rfl

/-- Characterization of `besEntails`. -/
@[simp, grind =] lemma besEntails_iff {At : Type u} {s : Sign}
    {Γ Δ : Set (Formula At)} {χ : Formula At} :
    besEntails s Γ Δ χ ↔ ∀ B : Base At, baseEntails B s Γ Δ χ := Iff.rfl

/-- Bilateral base-extension validity $\Vdash^s \varphi$ across all atomic bases. -/
def besValid {At : Type u} (s : Sign) (φ : Formula At) : Prop :=
  besEntails s ∅ ∅ φ

/-- Definitional unfolding of `besValid`. -/
lemma besValid_def {At : Type u} (s : Sign) (φ : Formula At) :
    besValid s φ = besEntails s ∅ ∅ φ := by rfl

/-- Characterization of `besValid`. -/
@[simp, grind =] lemma besValid_iff {At : Type u} {s : Sign} {φ : Formula At} :
    besValid s φ ↔ besEntails s ∅ ∅ φ := Iff.rfl

end Entailment

/-! ### Basic Lemmata -/

section BasicLemmata

/-- Atomic material entailment coincides with atomic derivability in every base. -/
theorem baseEntails_atom_iff_atomicDerives {At : Type u} {B : Base At} {s : Sign}
    {Γ_At Δ_At : Set At} {p : At} :
    baseEntails B s (Formula.atom '' Γ_At) (Formula.atom '' Δ_At) (.atom p) ↔
      AtomicDerives B s Γ_At Δ_At p := by
  constructor
  · intro h
    let C : Base At := B ∪
      ((fun q ↦ (⟨[], q, .pos⟩ : AtomicRule At)) '' Γ_At ∪
        (fun r ↦ (⟨[], r, .neg⟩ : AtomicRule At)) '' Δ_At)
    have hBC : B ⊆ C := Set.subset_union_left
    have hΓ : ∀ φ ∈ Formula.atom '' Γ_At, baseSupports C .pos φ := by
      rintro _ ⟨q, hq, rfl⟩
      let R : AtomicRule At := ⟨[], q, .pos⟩
      have hRC : R ∈ C := Or.inr (Or.inl ⟨q, hq, rfl⟩)
      exact (baseSupports_pos_atom C q).mpr (AtomicDerives.ofAxiom hRC (R.isAxiom_iff.mpr rfl))
    have hΔ : ∀ ψ ∈ Formula.atom '' Δ_At, baseSupports C .neg ψ := by
      rintro _ ⟨r, hr, rfl⟩
      let R : AtomicRule At := ⟨[], r, .neg⟩
      have hRC : R ∈ C := Or.inr (Or.inr ⟨r, hr, rfl⟩)
      exact (baseSupports_neg_atom C r).mpr (AtomicDerives.ofAxiom hRC (R.isAxiom_iff.mpr rfl))
    have hCder : AtomicDerives C s ∅ ∅ p :=
      (baseSupports_atom_iff C s p).mp (h C hBC hΓ hΔ)
    have hCspec : ∀ R ∈ C, R ∈ B ∨ (R.IsAxiom ∧ R.IsProofRule ∧ R.conclusion ∈ Γ_At) ∨
        (R.IsAxiom ∧ R.IsRefutRule ∧ R.conclusion ∈ Δ_At) := by
      intro R hR
      rcases hR with hRB | ⟨q, hq, rfl⟩ | ⟨r, hr, rfl⟩
      · exact Or.inl hRB
      · exact Or.inr (Or.inl ⟨(AtomicRule.isAxiom_iff).mpr rfl,
          (AtomicRule.isProofRule_iff).mpr rfl, hq⟩)
      · exact Or.inr (Or.inr ⟨(AtomicRule.isAxiom_iff).mpr rfl,
          (AtomicRule.isRefutRule_iff).mpr rfl, hr⟩)
    exact (hCder.elim_axioms hCspec).mono Set.Subset.rfl
      (by simp) (by simp)
  · intro h C hBC hΓ hΔ
    have hCder : AtomicDerives C s Γ_At Δ_At p :=
      h.mono hBC Set.Subset.rfl Set.Subset.rfl
    have hCut := hCder.cut
      (fun q hq ↦ (baseSupports_pos_atom C q).mp (hΓ _ ⟨q, hq, rfl⟩))
      (fun r hr ↦ (baseSupports_neg_atom C r).mp (hΔ _ ⟨r, hr, rfl⟩))
    exact (baseSupports_atom_iff C s p).mpr hCut

/-- Monotonicity of base support under base extensions. -/
theorem baseSupports_mono {At : Type u} {B C : Base At} (hBC : B ⊆ C)
    {s : Sign} {φ : Formula At} (h : baseSupports B s φ) : baseSupports C s φ := by
  induction φ generalizing B C s with
  | atom p =>
    exact (baseSupports_atom_iff C s p).mpr
      (((baseSupports_atom_iff B s p).mp h).mono hBC Set.Subset.rfl Set.Subset.rfl)
  | bot =>
    cases s with
    | pos =>
      intro p
      have hp := (baseSupports_pos_bot B).mp h p
      exact ⟨(baseSupports_pos_atom C p).mpr
        (((baseSupports_pos_atom B p).mp hp.1).mono hBC Set.Subset.rfl Set.Subset.rfl),
        (baseSupports_neg_atom C p).mpr
        (((baseSupports_neg_atom B p).mp hp.2).mono hBC Set.Subset.rfl Set.Subset.rfl)⟩
    | neg => trivial
  | top =>
    cases s with
    | pos => trivial
    | neg =>
      intro p
      have hp := (baseSupports_neg_top B).mp h p
      exact ⟨(baseSupports_pos_atom C p).mpr
        (((baseSupports_pos_atom B p).mp hp.1).mono hBC Set.Subset.rfl Set.Subset.rfl),
        (baseSupports_neg_atom C p).mpr
        (((baseSupports_neg_atom B p).mp hp.2).mono hBC Set.Subset.rfl Set.Subset.rfl)⟩
  | and φ ψ ih₁ ih₂ =>
    cases s with
    | pos => exact ⟨ih₁ hBC h.1, ih₂ hBC h.2⟩
    | neg => exact fun D hCD p ↦ h D (hBC.trans hCD) p
  | or φ ψ ih₁ ih₂ =>
    cases s with
    | pos => exact fun D hCD p ↦ h D (hBC.trans hCD) p
    | neg => exact ⟨ih₁ hBC h.1, ih₂ hBC h.2⟩
  | imp φ ψ ih₁ ih₂ =>
    cases s with
    | pos => exact fun D hCD hφ ↦ h D (hBC.trans hCD) hφ
    | neg => exact ⟨ih₁ hBC h.1, ih₂ hBC h.2⟩
  | coimp φ ψ ih₁ ih₂ =>
    cases s with
    | pos => exact ⟨ih₁ hBC h.1, ih₂ hBC h.2⟩
    | neg => exact fun D hCD hψ ↦ h D (hBC.trans hCD) hψ

/-- Monotonicity of material base entailment under base extensions. -/
theorem baseEntails_mono {At : Type u} {B C : Base At} (hBC : B ⊆ C)
    {s : Sign} {Γ Δ : Set (Formula At)} {χ : Formula At}
    (h : baseEntails B s Γ Δ χ) : baseEntails C s Γ Δ χ :=
  fun D hCD hΓ hΔ ↦ h D (hBC.trans hCD) hΓ hΔ

/-- Context weakening for material base entailment. -/
theorem baseEntails_weakening {At : Type u} {B : Base At} {s : Sign}
    {Γ Γ' Δ Δ' : Set (Formula At)} {χ : Formula At}
    (hΓ : Γ ⊆ Γ') (hΔ : Δ ⊆ Δ')
    (h : baseEntails B s Γ Δ χ) : baseEntails B s Γ' Δ' χ :=
  fun C hBC hCΓ hCΔ ↦ h C hBC (fun φ hφ ↦ hCΓ φ (hΓ hφ)) (fun ψ hψ ↦ hCΔ ψ (hΔ hψ))

/-- Empty-context material entailment in a base `B` coincides with base support in `B`. -/
theorem baseEntails_empty_iff {At : Type u} {B : Base At} {s : Sign} {χ : Formula At} :
    baseEntails B s ∅ ∅ χ ↔ baseSupports B s χ :=
  ⟨fun h ↦ h B Set.Subset.rfl (fun _ hmem ↦ False.elim hmem) (fun _ hmem ↦ False.elim hmem),
    fun h _ hBC _ _ ↦ baseSupports_mono hBC h⟩

/-- Logical validity `besValid s φ` holds iff every base `B` supports `φ` with polarity `s`. -/
theorem besValid_iff_forall_baseSupports {At : Type u} {s : Sign} {φ : Formula At} :
    besValid s φ ↔ ∀ B : Base At, baseSupports B s φ := by
  simp only [besValid_iff, besEntails_iff, baseEntails_empty_iff]

private lemma elim_pair_baseSupports {At : Type u} {Γ₁ Δ₁ Γ₂ Δ₂ : Set (Formula At)}
    {B : Base At} {s : Sign} {χ : Formula At}
    (hel : ∀ C : Base At, B ⊆ C → ∀ p : At,
      (baseEntails C .pos Γ₁ Δ₁ (.atom p) → baseEntails C .pos Γ₂ Δ₂ (.atom p) →
        baseSupports C .pos (.atom p)) ∧
      (baseEntails C .neg Γ₁ Δ₁ (.atom p) → baseEntails C .neg Γ₂ Δ₂ (.atom p) →
        baseSupports C .neg (.atom p)))
    (h₁ : baseEntails B s Γ₁ Δ₁ χ) (h₂ : baseEntails B s Γ₂ Δ₂ χ) :
    baseSupports B s χ := by
  induction χ generalizing B s with
  | atom p =>
    cases s with
    | pos => exact (hel B Set.Subset.rfl p).1 h₁ h₂
    | neg => exact (hel B Set.Subset.rfl p).2 h₁ h₂
  | bot =>
    cases s with
    | pos =>
      intro p
      have h₁pos : baseEntails B .pos Γ₁ Δ₁ (.atom p) :=
        fun C hBC hΓ hΔ ↦ ((baseSupports_pos_bot C).mp (h₁ C hBC hΓ hΔ) p).1
      have h₁neg : baseEntails B .neg Γ₁ Δ₁ (.atom p) :=
        fun C hBC hΓ hΔ ↦ ((baseSupports_pos_bot C).mp (h₁ C hBC hΓ hΔ) p).2
      have h₂pos : baseEntails B .pos Γ₂ Δ₂ (.atom p) :=
        fun C hBC hΓ hΔ ↦ ((baseSupports_pos_bot C).mp (h₂ C hBC hΓ hΔ) p).1
      have h₂neg : baseEntails B .neg Γ₂ Δ₂ (.atom p) :=
        fun C hBC hΓ hΔ ↦ ((baseSupports_pos_bot C).mp (h₂ C hBC hΓ hΔ) p).2
      exact ⟨(hel B Set.Subset.rfl p).1 h₁pos h₂pos, (hel B Set.Subset.rfl p).2 h₁neg h₂neg⟩
    | neg => trivial
  | top =>
    cases s with
    | pos => trivial
    | neg =>
      intro p
      have h₁pos : baseEntails B .pos Γ₁ Δ₁ (.atom p) :=
        fun C hBC hΓ hΔ ↦ ((baseSupports_neg_top C).mp (h₁ C hBC hΓ hΔ) p).1
      have h₁neg : baseEntails B .neg Γ₁ Δ₁ (.atom p) :=
        fun C hBC hΓ hΔ ↦ ((baseSupports_neg_top C).mp (h₁ C hBC hΓ hΔ) p).2
      have h₂pos : baseEntails B .pos Γ₂ Δ₂ (.atom p) :=
        fun C hBC hΓ hΔ ↦ ((baseSupports_neg_top C).mp (h₂ C hBC hΓ hΔ) p).1
      have h₂neg : baseEntails B .neg Γ₂ Δ₂ (.atom p) :=
        fun C hBC hΓ hΔ ↦ ((baseSupports_neg_top C).mp (h₂ C hBC hΓ hΔ) p).2
      exact ⟨(hel B Set.Subset.rfl p).1 h₁pos h₂pos, (hel B Set.Subset.rfl p).2 h₁neg h₂neg⟩
  | and σ τ ih₁ ih₂ =>
    cases s with
    | pos =>
      refine ⟨ih₁ hel ?_ ?_, ih₂ hel ?_ ?_⟩
      · exact fun C hBC hΓ hΔ ↦ (h₁ C hBC hΓ hΔ).1
      · exact fun C hBC hΓ hΔ ↦ (h₂ C hBC hΓ hΔ).1
      · exact fun C hBC hΓ hΔ ↦ (h₁ C hBC hΓ hΔ).2
      · exact fun C hBC hΓ hΔ ↦ (h₂ C hBC hΓ hΔ).2
    | neg =>
      rw [baseSupports_neg_and_iff_baseEntails]
      intro C hBC p
      have helC := fun D hCD q ↦ hel D (hBC.trans hCD) q
      constructor
      · intro hσ hτ
        refine (helC C Set.Subset.rfl p).1 ?_ ?_
        · intro D hCD hDΓ hDΔ
          have hD := (baseSupports_neg_and_iff_baseEntails D σ τ).mp
            (h₁ D (hBC.trans hCD) hDΓ hDΔ) D Set.Subset.rfl p
          exact hD.1 (baseEntails_mono hCD hσ) (baseEntails_mono hCD hτ)
        · intro D hCD hDΓ hDΔ
          have hD := (baseSupports_neg_and_iff_baseEntails D σ τ).mp
            (h₂ D (hBC.trans hCD) hDΓ hDΔ) D Set.Subset.rfl p
          exact hD.1 (baseEntails_mono hCD hσ) (baseEntails_mono hCD hτ)
      · intro hσ hτ
        refine (helC C Set.Subset.rfl p).2 ?_ ?_
        · intro D hCD hDΓ hDΔ
          have hD := (baseSupports_neg_and_iff_baseEntails D σ τ).mp
            (h₁ D (hBC.trans hCD) hDΓ hDΔ) D Set.Subset.rfl p
          exact hD.2 (baseEntails_mono hCD hσ) (baseEntails_mono hCD hτ)
        · intro D hCD hDΓ hDΔ
          have hD := (baseSupports_neg_and_iff_baseEntails D σ τ).mp
            (h₂ D (hBC.trans hCD) hDΓ hDΔ) D Set.Subset.rfl p
          exact hD.2 (baseEntails_mono hCD hσ) (baseEntails_mono hCD hτ)
  | or σ τ ih₁ ih₂ =>
    cases s with
    | pos =>
      rw [baseSupports_pos_or_iff_baseEntails]
      intro C hBC p
      have helC := fun D hCD q ↦ hel D (hBC.trans hCD) q
      constructor
      · intro hσ hτ
        refine (helC C Set.Subset.rfl p).1 ?_ ?_
        · intro D hCD hDΓ hDΔ
          have hD := (baseSupports_pos_or_iff_baseEntails D σ τ).mp
            (h₁ D (hBC.trans hCD) hDΓ hDΔ) D Set.Subset.rfl p
          exact hD.1 (baseEntails_mono hCD hσ) (baseEntails_mono hCD hτ)
        · intro D hCD hDΓ hDΔ
          have hD := (baseSupports_pos_or_iff_baseEntails D σ τ).mp
            (h₂ D (hBC.trans hCD) hDΓ hDΔ) D Set.Subset.rfl p
          exact hD.1 (baseEntails_mono hCD hσ) (baseEntails_mono hCD hτ)
      · intro hσ hτ
        refine (helC C Set.Subset.rfl p).2 ?_ ?_
        · intro D hCD hDΓ hDΔ
          have hD := (baseSupports_pos_or_iff_baseEntails D σ τ).mp
            (h₁ D (hBC.trans hCD) hDΓ hDΔ) D Set.Subset.rfl p
          exact hD.2 (baseEntails_mono hCD hσ) (baseEntails_mono hCD hτ)
        · intro D hCD hDΓ hDΔ
          have hD := (baseSupports_pos_or_iff_baseEntails D σ τ).mp
            (h₂ D (hBC.trans hCD) hDΓ hDΔ) D Set.Subset.rfl p
          exact hD.2 (baseEntails_mono hCD hσ) (baseEntails_mono hCD hτ)
    | neg =>
      refine ⟨ih₁ hel ?_ ?_, ih₂ hel ?_ ?_⟩
      · exact fun C hBC hΓ hΔ ↦ (h₁ C hBC hΓ hΔ).1
      · exact fun C hBC hΓ hΔ ↦ (h₂ C hBC hΓ hΔ).1
      · exact fun C hBC hΓ hΔ ↦ (h₁ C hBC hΓ hΔ).2
      · exact fun C hBC hΓ hΔ ↦ (h₂ C hBC hΓ hΔ).2
  | imp σ τ ih₁ ih₂ =>
    cases s with
    | pos =>
      intro C hBC hσ
      refine ih₂ (fun D hCD q ↦ hel D (hBC.trans hCD) q) ?_ ?_
      · exact fun D hCD hDΓ hDΔ ↦ h₁ D (hBC.trans hCD) hDΓ hDΔ D Set.Subset.rfl
          (baseSupports_mono hCD hσ)
      · exact fun D hCD hDΓ hDΔ ↦ h₂ D (hBC.trans hCD) hDΓ hDΔ D Set.Subset.rfl
          (baseSupports_mono hCD hσ)
    | neg =>
      refine ⟨ih₁ hel ?_ ?_, ih₂ hel ?_ ?_⟩
      · exact fun C hBC hΓ hΔ ↦ (h₁ C hBC hΓ hΔ).1
      · exact fun C hBC hΓ hΔ ↦ (h₂ C hBC hΓ hΔ).1
      · exact fun C hBC hΓ hΔ ↦ (h₁ C hBC hΓ hΔ).2
      · exact fun C hBC hΓ hΔ ↦ (h₂ C hBC hΓ hΔ).2
  | coimp σ τ ih₁ ih₂ =>
    cases s with
    | pos =>
      refine ⟨ih₁ hel ?_ ?_, ih₂ hel ?_ ?_⟩
      · exact fun C hBC hΓ hΔ ↦ (h₁ C hBC hΓ hΔ).1
      · exact fun C hBC hΓ hΔ ↦ (h₂ C hBC hΓ hΔ).1
      · exact fun C hBC hΓ hΔ ↦ (h₁ C hBC hΓ hΔ).2
      · exact fun C hBC hΓ hΔ ↦ (h₂ C hBC hΓ hΔ).2
    | neg =>
      intro C hBC hτ
      refine ih₁ (fun D hCD q ↦ hel D (hBC.trans hCD) q) ?_ ?_
      · exact fun D hCD hDΓ hDΔ ↦ h₁ D (hBC.trans hCD) hDΓ hDΔ D Set.Subset.rfl
          (baseSupports_mono hCD hτ)
      · exact fun D hCD hDΓ hDΔ ↦ h₂ D (hBC.trans hCD) hDΓ hDΔ D Set.Subset.rfl
          (baseSupports_mono hCD hτ)

/-- Generalized disjunction elimination for bilateral base support. -/
theorem or_elim_baseSupports {At : Type u} {B : Base At} {s : Sign} {φ ψ χ : Formula At}
    (hor : baseSupports B .pos (φ.or ψ))
    (hφ : baseEntails B s {φ} ∅ χ)
    (hψ : baseEntails B s {ψ} ∅ χ) :
    baseSupports B s χ :=
  elim_pair_baseSupports ((baseSupports_pos_or_iff_baseEntails B φ ψ).mp hor) hφ hψ

/-- Generalized negative conjunction elimination for bilateral base support. -/
theorem and_elim_neg_baseSupports {At : Type u} {B : Base At} {s : Sign} {φ ψ χ : Formula At}
    (hand : baseSupports B .neg (φ.and ψ))
    (hφ : baseEntails B s ∅ {φ} χ)
    (hψ : baseEntails B s ∅ {ψ} χ) :
    baseSupports B s χ :=
  elim_pair_baseSupports ((baseSupports_neg_and_iff_baseEntails B φ ψ).mp hand) hφ hψ

private lemma all_atoms_mono {At : Type u} {B C : Base At} (hBC : B ⊆ C)
    (h : ∀ p : At, baseSupports B .pos (.atom p) ∧ baseSupports B .neg (.atom p)) :
    ∀ p : At, baseSupports C .pos (.atom p) ∧ baseSupports C .neg (.atom p) :=
  fun p ↦ ⟨baseSupports_mono hBC (h p).1, baseSupports_mono hBC (h p).2⟩

private lemma exfalso_of_all_atoms {At : Type u} {B : Base At}
    (h : ∀ p : At, baseSupports B .pos (.atom p) ∧ baseSupports B .neg (.atom p))
    (s : Sign) (χ : Formula At) : baseSupports B s χ := by
  induction χ generalizing B s with
  | atom p =>
    cases s with
    | pos => exact (h p).1
    | neg => exact (h p).2
  | bot =>
    cases s with
    | pos => exact h
    | neg => trivial
  | top =>
    cases s with
    | pos => trivial
    | neg => exact h
  | and φ ψ ih₁ ih₂ =>
    cases s with
    | pos => exact ⟨ih₁ h .pos, ih₂ h .pos⟩
    | neg =>
      intro C hBC p
      exact ⟨fun _ _ ↦ (all_atoms_mono hBC h p).1, fun _ _ ↦ (all_atoms_mono hBC h p).2⟩
  | or φ ψ ih₁ ih₂ =>
    cases s with
    | pos =>
      intro C hBC p
      exact ⟨fun _ _ ↦ (all_atoms_mono hBC h p).1, fun _ _ ↦ (all_atoms_mono hBC h p).2⟩
    | neg => exact ⟨ih₁ h .neg, ih₂ h .neg⟩
  | imp φ ψ ih₁ ih₂ =>
    cases s with
    | pos => exact fun C hBC _ ↦ ih₂ (all_atoms_mono hBC h) .pos
    | neg => exact ⟨ih₁ h .pos, ih₂ h .neg⟩
  | coimp φ ψ ih₁ ih₂ =>
    cases s with
    | pos => exact ⟨ih₁ h .pos, ih₂ h .neg⟩
    | neg => exact fun C hBC _ ↦ ih₁ (all_atoms_mono hBC h) .neg

/-- Bilateral ex falso from positive support of falsum `bot`. -/
theorem bot_pos_exfalso {At : Type u} {B : Base At} {s : Sign} {χ : Formula At}
    (h : baseSupports B .pos .bot) : baseSupports B s χ :=
  exfalso_of_all_atoms ((baseSupports_pos_bot B).mp h) s χ

/-- Bilateral ex falso from negative support of verum `top`. -/
theorem top_neg_exfalso {At : Type u} {B : Base At} {s : Sign} {χ : Formula At}
    (h : baseSupports B .neg .top) : baseSupports B s χ :=
  exfalso_of_all_atoms ((baseSupports_neg_top B).mp h) s χ

end BasicLemmata

/-! ### Soundness of $\mathsf{N2Int}^*$ and $\mathsf{N2Int}$ -/

section Soundness

/-- Soundness of $\mathsf{N2Int}^*$ with respect to bilateral base-extension entailment. -/
theorem besSoundness {At : Type u} {s : Sign} {Γ Δ : Set (Formula At)} {χ : Formula At}
    (h : ND2IntStarDerives s Γ Δ χ) : besEntails s Γ Δ χ := by
  induction h with
  | assumePos hm => exact fun _ _ _ hΓ _ ↦ hΓ _ hm
  | assumeNeg hm => exact fun _ _ _ _ hΔ ↦ hΔ _ hm
  | @impIntroPos Γ Δ φ ψ _ ih =>
    intro B C _ hΓ hΔ
    rw [baseSupports_pos_imp]
    intro D hCD hDφ
    refine ih D D Set.Subset.rfl (fun θ hθ ↦ ?_)
      (fun ξ hξ ↦ baseSupports_mono hCD (hΔ ξ hξ))
    rcases Set.mem_insert_iff.mp hθ with rfl | hθ'
    · exact hDφ
    · exact baseSupports_mono hCD (hΓ θ hθ')
  | impElimPos _ _ ih₁ ih₂ =>
    intro B C _ hΓ hΔ
    exact (baseSupports_pos_imp C _ _).mp (ih₁ C C Set.Subset.rfl hΓ hΔ)
      C Set.Subset.rfl (ih₂ C C Set.Subset.rfl hΓ hΔ)
  | orIntroPosL _ ih =>
    intro B C _ hΓ hΔ
    have hφ := ih C C Set.Subset.rfl hΓ hΔ
    rw [baseSupports_pos_or]
    intro D hCD p
    exact ⟨fun hDφ _ ↦ hDφ D Set.Subset.rfl (baseSupports_mono hCD hφ),
      fun hDφ _ ↦ hDφ D Set.Subset.rfl (baseSupports_mono hCD hφ)⟩
  | orIntroPosR _ ih =>
    intro B C _ hΓ hΔ
    have hψ := ih C C Set.Subset.rfl hΓ hΔ
    rw [baseSupports_pos_or]
    intro D hCD p
    exact ⟨fun _ hDψ ↦ hDψ D Set.Subset.rfl (baseSupports_mono hCD hψ),
      fun _ hDψ ↦ hDψ D Set.Subset.rfl (baseSupports_mono hCD hψ)⟩
  | @orElimPos s Γ Δ φ ψ χ _ _ _ ih₁ ih₂ ih₃ =>
    intro B C _ hΓ hΔ
    refine or_elim_baseSupports (ih₁ C C Set.Subset.rfl hΓ hΔ) ?_ ?_
    · intro D hCD hDφ _
      refine ih₂ D D Set.Subset.rfl (fun θ hθ ↦ ?_)
        (fun ξ hξ ↦ baseSupports_mono hCD (hΔ ξ hξ))
      rcases Set.mem_insert_iff.mp hθ with rfl | hθ'
      · exact hDφ _ (Set.mem_singleton _)
      · exact baseSupports_mono hCD (hΓ θ hθ')
    · intro D hCD hDψ _
      refine ih₃ D D Set.Subset.rfl (fun θ hθ ↦ ?_)
        (fun ξ hξ ↦ baseSupports_mono hCD (hΔ ξ hξ))
      rcases Set.mem_insert_iff.mp hθ with rfl | hθ'
      · exact hDψ _ (Set.mem_singleton _)
      · exact baseSupports_mono hCD (hΓ θ hθ')
  | andIntroPos _ _ ih₁ ih₂ =>
    intro B C _ hΓ hΔ
    exact ⟨ih₁ C C Set.Subset.rfl hΓ hΔ, ih₂ C C Set.Subset.rfl hΓ hΔ⟩
  | andElimPosL _ ih => exact fun _ C _ hΓ hΔ ↦ (ih C C Set.Subset.rfl hΓ hΔ).1
  | andElimPosR _ ih => exact fun _ C _ hΓ hΔ ↦ (ih C C Set.Subset.rfl hΓ hΔ).2
  | coimpIntroPos _ _ ih₁ ih₂ =>
    intro B C _ hΓ hΔ
    exact ⟨ih₁ C C Set.Subset.rfl hΓ hΔ, ih₂ C C Set.Subset.rfl hΓ hΔ⟩
  | coimpElimPosL _ ih => exact fun _ C _ hΓ hΔ ↦ (ih C C Set.Subset.rfl hΓ hΔ).1
  | coimpElimPosR _ ih => exact fun _ C _ hΓ hΔ ↦ (ih C C Set.Subset.rfl hΓ hΔ).2
  | botElimPos _ ih =>
    exact fun _ C _ hΓ hΔ ↦ bot_pos_exfalso (ih C C Set.Subset.rfl hΓ hΔ)
  | topIntroPos => exact fun _ _ _ _ _ ↦ trivial
  | @coimpIntroNeg Γ Δ φ ψ _ ih =>
    intro B C _ hΓ hΔ
    rw [baseSupports_neg_coimp]
    intro D hCD hDψ
    refine ih D D Set.Subset.rfl (fun θ hθ ↦ baseSupports_mono hCD (hΓ θ hθ))
      (fun ξ hξ ↦ ?_)
    rcases Set.mem_insert_iff.mp hξ with rfl | hξ'
    · exact hDψ
    · exact baseSupports_mono hCD (hΔ ξ hξ')
  | coimpElimNeg _ _ ih₁ ih₂ =>
    intro B C _ hΓ hΔ
    exact (baseSupports_neg_coimp C _ _).mp (ih₁ C C Set.Subset.rfl hΓ hΔ)
      C Set.Subset.rfl (ih₂ C C Set.Subset.rfl hΓ hΔ)
  | andIntroNegL _ ih =>
    intro B C _ hΓ hΔ
    have hφ := ih C C Set.Subset.rfl hΓ hΔ
    rw [baseSupports_neg_and]
    intro D hCD p
    exact ⟨fun hDφ _ ↦ hDφ D Set.Subset.rfl (baseSupports_mono hCD hφ),
      fun hDφ _ ↦ hDφ D Set.Subset.rfl (baseSupports_mono hCD hφ)⟩
  | andIntroNegR _ ih =>
    intro B C _ hΓ hΔ
    have hψ := ih C C Set.Subset.rfl hΓ hΔ
    rw [baseSupports_neg_and]
    intro D hCD p
    exact ⟨fun _ hDψ ↦ hDψ D Set.Subset.rfl (baseSupports_mono hCD hψ),
      fun _ hDψ ↦ hDψ D Set.Subset.rfl (baseSupports_mono hCD hψ)⟩
  | @andElimNeg s Γ Δ φ ψ χ _ _ _ ih₁ ih₂ ih₃ =>
    intro B C _ hΓ hΔ
    refine and_elim_neg_baseSupports (ih₁ C C Set.Subset.rfl hΓ hΔ) ?_ ?_
    · intro D hCD _ hDφ
      refine ih₂ D D Set.Subset.rfl (fun θ hθ ↦ baseSupports_mono hCD (hΓ θ hθ))
        (fun ξ hξ ↦ ?_)
      rcases Set.mem_insert_iff.mp hξ with rfl | hξ'
      · exact hDφ _ (Set.mem_singleton _)
      · exact baseSupports_mono hCD (hΔ ξ hξ')
    · intro D hCD _ hDψ
      refine ih₃ D D Set.Subset.rfl (fun θ hθ ↦ baseSupports_mono hCD (hΓ θ hθ))
        (fun ξ hξ ↦ ?_)
      rcases Set.mem_insert_iff.mp hξ with rfl | hξ'
      · exact hDψ _ (Set.mem_singleton _)
      · exact baseSupports_mono hCD (hΔ ξ hξ')
  | orIntroNeg _ _ ih₁ ih₂ =>
    intro B C _ hΓ hΔ
    exact ⟨ih₁ C C Set.Subset.rfl hΓ hΔ, ih₂ C C Set.Subset.rfl hΓ hΔ⟩
  | orElimNegL _ ih => exact fun _ C _ hΓ hΔ ↦ (ih C C Set.Subset.rfl hΓ hΔ).1
  | orElimNegR _ ih => exact fun _ C _ hΓ hΔ ↦ (ih C C Set.Subset.rfl hΓ hΔ).2
  | impIntroNeg _ _ ih₁ ih₂ =>
    intro B C _ hΓ hΔ
    exact ⟨ih₁ C C Set.Subset.rfl hΓ hΔ, ih₂ C C Set.Subset.rfl hΓ hΔ⟩
  | impElimNegL _ ih => exact fun _ C _ hΓ hΔ ↦ (ih C C Set.Subset.rfl hΓ hΔ).1
  | impElimNegR _ ih => exact fun _ C _ hΓ hΔ ↦ (ih C C Set.Subset.rfl hΓ hΔ).2
  | topElimNeg _ ih =>
    exact fun _ C _ hΓ hΔ ↦ top_neg_exfalso (ih C C Set.Subset.rfl hΓ hΔ)
  | botIntroNeg => exact fun _ _ _ _ _ ↦ trivial

/-- Soundness of $\mathsf{N2Int}$ with respect to bilateral base-extension entailment. -/
theorem nd2IntDerives_besSoundness {At : Type u} {s : Sign}
    {Γ Δ : Set (Formula At)} {χ : Formula At}
    (h : ND2IntDerives s Γ Δ χ) : besEntails s Γ Δ χ :=
  besSoundness h.toStar

end Soundness

/-! ### Non-Triviality and Running-Example Sanity Checks -/

section NonTriviality

/-- No atom is derivable from empty assumptions in the empty base. -/
theorem not_atomicDerives_empty {At : Type u} (s : Sign) (p : At) :
    ¬ AtomicDerives (∅ : Base At) s ∅ ∅ p := by
  intro h
  rw [atomicDerives_iff] at h
  obtain ⟨t, ht, _, _, hΓ, hΔ⟩ := h
  cases t with
  | assumePos q =>
    simp only [AtomicTree.proofAssumps_assumePos, Set.singleton_subset_iff,
      Set.mem_empty_iff_false] at hΓ
  | assumeNeg q =>
    simp only [AtomicTree.refutAssumps_assumeNeg, Set.singleton_subset_iff,
      Set.mem_empty_iff_false] at hΔ
  | rule R children =>
    rw [AtomicTree.isDeductionIn_rule] at ht
    exact Set.notMem_empty R ht.1

/-- The empty base over `ℕ` does not positively support falsum `bot`. -/
theorem not_baseSupports_empty_pos_bot : ¬ baseSupports (∅ : Base ℕ) .pos .bot := by
  intro h
  exact not_atomicDerives_empty .pos (0 : ℕ)
    ((baseSupports_pos_atom (∅ : Base ℕ) 0).mp ((baseSupports_pos_bot (∅ : Base ℕ)).mp h 0).1)

/-- The empty base over `ℕ` does not negatively support verum `top`. -/
theorem not_baseSupports_empty_neg_top : ¬ baseSupports (∅ : Base ℕ) .neg .top := by
  intro h
  exact not_atomicDerives_empty .pos (0 : ℕ)
    ((baseSupports_pos_atom (∅ : Base ℕ) 0).mp ((baseSupports_neg_top (∅ : Base ℕ)).mp h 0).1)

/-- Falsum `bot` is not positively valid in bilateral base-extension semantics over `ℕ`. -/
theorem not_besValid_pos_bot : ¬ besValid (At := ℕ) .pos .bot :=
  fun h ↦ not_baseSupports_empty_pos_bot (besValid_iff_forall_baseSupports.mp h ∅)

/-- Verum `top` is not negatively valid in bilateral base-extension semantics over `ℕ`. -/
theorem not_besValid_neg_top : ¬ besValid (At := ℕ) .neg .top :=
  fun h ↦ not_baseSupports_empty_neg_top (besValid_iff_forall_baseSupports.mp h ∅)

/-- Consistency check: `bot` has no empty-context proof in $\mathsf{N2Int}^*$ over `ℕ`. -/
theorem not_nd2IntStarDerives_pos_bot :
    ¬ ND2IntStarDerives .pos (∅ : Set (Formula ℕ)) ∅ .bot :=
  fun h ↦ not_besValid_pos_bot (besValid_iff.mpr (besSoundness h))

/-- Consistency check: `top` has no empty-context refutation in $\mathsf{N2Int}^*$ over `ℕ`. -/
theorem not_nd2IntStarDerives_neg_top :
    ¬ ND2IntStarDerives .neg (∅ : Set (Formula ℕ)) ∅ .top :=
  fun h ↦ not_besValid_neg_top (besValid_iff.mpr (besSoundness h))

/-- Sanity check on `exampleBase`: atom `s` (`3`) is positively supported. -/
theorem exampleBase_supports_pos_s : baseSupports exampleBase .pos (.atom 3) :=
  (baseSupports_pos_atom exampleBase 3).mpr exampleBase_derives_pos_s

/-- Sanity check on `exampleBase`: atom `r` (`2`) is not negatively supported. -/
theorem not_exampleBase_supports_neg_r : ¬ baseSupports exampleBase .neg (.atom 2) :=
  fun h ↦ not_exampleBase_derives_neg_r_empty ((baseSupports_neg_atom exampleBase 2).mp h)

/-- Sanity check on `exampleBase`: `∅; {q} ⊩^- r` (`1` refuting `2`) holds materially. -/
theorem exampleBase_entails_neg_r :
    baseEntails exampleBase .neg ∅ {.atom 1} (.atom 2) := by
  have hmem :
      baseEntails exampleBase .neg (Formula.atom '' (∅ : Set (Fin 4)))
        (Formula.atom '' ({1} : Set (Fin 4))) (.atom 2) :=
    baseEntails_atom_iff_atomicDerives.mpr exampleBase_derives_neg_r
  simpa using hmem

end NonTriviality

end Papers.arxiv_2505_01593
