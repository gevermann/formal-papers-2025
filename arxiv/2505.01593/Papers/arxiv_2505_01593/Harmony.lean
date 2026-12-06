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

public import Papers.arxiv_2505_01593.Semantics

/-!
# Bilateral Semantic Harmony and Syntactic Horizontal Duality

Weak and strong bilateral semantic harmony for bilateral base-extension semantics of
$\mathsf{2Int}$, global semantic harmony across all atomic bases, syntactic horizontal duality
(horizontal inversion) for the natural deduction systems $\mathsf{N2Int}^*$ and $\mathsf{N2Int}$,
and concrete duality sanity checks on the running four-rule atomic base, formalized under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_01593.baseSupports_atom_dual_iff`: atomic duality for base support.
- `Papers.arxiv_2505_01593.baseSupports_dual`,
  `Papers.arxiv_2505_01593.baseSupports_dual_iff`: weak bilateral semantic harmony
  $\Vdash^s_{\mathcal{B}} \varphi \iff \Vdash^{s^{\mathbb{D}}}_{\mathcal{B}^{\mathbb{D}}}
  \varphi^{\mathbb{D}}$.
- `Papers.arxiv_2505_01593.baseEntails_dual`,
  `Papers.arxiv_2505_01593.baseEntails_dual_iff`: strong bilateral semantic harmony
  $\Gamma; \Delta \Vdash^s_{\mathcal{B}} \chi \iff \Delta^{\mathbb{D}}; \Gamma^{\mathbb{D}}
  \Vdash^{s^{\mathbb{D}}}_{\mathcal{B}^{\mathbb{D}}} \chi^{\mathbb{D}}$.
- `Papers.arxiv_2505_01593.besEntails_dual`,
  `Papers.arxiv_2505_01593.besEntails_dual_iff`: global strong bilateral semantic harmony.
- `Papers.arxiv_2505_01593.besValid_dual`,
  `Papers.arxiv_2505_01593.besValid_dual_iff`: global weak bilateral semantic harmony.
- `Papers.arxiv_2505_01593.nd2IntStarDerives_dual`,
  `Papers.arxiv_2505_01593.nd2IntStarDerives_dual_iff`,
  `Papers.arxiv_2505_01593.nd2IntDerives_dual`,
  `Papers.arxiv_2505_01593.nd2IntDerives_dual_iff`: syntactic horizontal duality for
  $\mathsf{N2Int}^*$ and $\mathsf{N2Int}$.
- `Papers.arxiv_2505_01593.exampleBase_dual_supports_neg_s`,
  `Papers.arxiv_2505_01593.not_exampleBase_dual_supports_pos_r`,
  `Papers.arxiv_2505_01593.exampleBase_dual_entails_pos_r`: running-example duality checks.

## Source correspondence

- `sn-article.tex` §2.6 ("Semantic harmony", lines 2680–3180):
  - Corollary 1 (`sn-article.tex:2931`): `baseSupports_atom_dual_iff`.
  - Theorem 7 (`sn-article.tex:3010`, "Weak bilateral semantic harmony"): `baseSupports_dual_iff`.
  - Corollary 2 (`sn-article.tex:3140`, "Strong bilateral semantic harmony"):
    `baseEntails_dual_iff`.
  - Global harmony and horizontal inversion / fragment embeddings (lines 3166–3178):
    `besEntails_dual_iff`, `besValid_dual_iff`, `nd2IntStarDerives_dual_iff`,
    `nd2IntDerives_dual_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_01593

universe u

/-! ### Weak and Strong Bilateral Semantic Harmony -/

section SemanticHarmony

/-- Atomic duality for base support: an atomic base `B` supports `atom p` with polarity `s` iff
its dual base `B.dual` supports `atom p` with dual polarity `s.dual`. -/
theorem baseSupports_atom_dual_iff {At : Type u} {B : Base At} {s : Sign} {p : At} :
    baseSupports B s (.atom p) ↔ baseSupports B.dual s.dual (.atom p) := by
  rw [baseSupports_atom_iff, AtomicDerives.dual_iff, ← baseSupports_atom_iff]

private lemma dual_ih_of_ih {At : Type u} {φ : Formula At}
    (ih : ∀ {B : Base At} {s : Sign}, baseSupports B s φ ↔ baseSupports B.dual s.dual φ.dual) :
    ∀ {B : Base At} {s : Sign},
      baseSupports B s φ.dual ↔ baseSupports B.dual s.dual φ.dual.dual := by
  intro B s
  rw [Formula.dual_dual]
  have h := ih (B := B.dual) (s := s.dual)
  simpa [Base.dual_dual, Sign.dual_dual] using h.symm

private lemma dual_elim_branch_iff {At : Type u} {φ : Formula At}
    (ih : ∀ {B : Base At} {s : Sign}, baseSupports B s φ ↔ baseSupports B.dual s.dual φ.dual)
    (C : Base At) (q : Sign) (p : At) :
    (∀ D : Base At, C ⊆ D → baseSupports D .pos φ → baseSupports D q (.atom p)) ↔
      (∀ D : Base At, C.dual ⊆ D → baseSupports D .neg φ.dual →
        baseSupports D q.dual (.atom p)) := by
  constructor
  · intro h D hCD hDφ
    have hD' : C ⊆ D.dual := Base.dual_subset_iff.mp hCD
    have hφ' : baseSupports D.dual .pos φ :=
      (ih (B := D.dual) (s := .pos)).mpr (by simpa [Base.dual_dual] using hDφ)
    simpa [Base.dual_dual] using baseSupports_atom_dual_iff.mp (h D.dual hD' hφ')
  · intro h D hCD hDφ
    have hD' : C.dual ⊆ D.dual := Base.dual_mono hCD
    have hφ' : baseSupports D.dual .neg φ.dual := by
      simpa [Sign.dual_pos] using (ih (B := D) (s := .pos)).mp hDφ
    have hres := h D.dual hD' hφ'
    simpa [Base.dual_dual] using (baseSupports_atom_dual_iff (B := D) (s := q)).mpr hres

private lemma baseSupports_pos_or_dual_iff {At : Type u} {B : Base At} {φ ψ : Formula At}
    (ih₁ : ∀ {C : Base At} {s : Sign}, baseSupports C s φ ↔ baseSupports C.dual s.dual φ.dual)
    (ih₂ : ∀ {C : Base At} {s : Sign}, baseSupports C s ψ ↔ baseSupports C.dual s.dual ψ.dual) :
    baseSupports B .pos (φ.or ψ) ↔ baseSupports B.dual .neg (φ.or ψ).dual := by
  rw [baseSupports_pos_or, Formula.dual_or, baseSupports_neg_and]
  constructor
  · intro h C hBC p
    have hC := h C.dual (Base.dual_subset_iff.mp hBC) p
    refine ⟨fun hφ hψ ↦ ?_, fun hφ hψ ↦ ?_⟩
    · have h1 := (dual_elim_branch_iff ih₁ C.dual .neg p).mpr (by simpa [Base.dual_dual] using hφ)
      have h2 := (dual_elim_branch_iff ih₂ C.dual .neg p).mpr (by simpa [Base.dual_dual] using hψ)
      simpa [Base.dual_dual] using baseSupports_atom_dual_iff.mp (hC.2 h1 h2)
    · have h1 := (dual_elim_branch_iff ih₁ C.dual .pos p).mpr (by simpa [Base.dual_dual] using hφ)
      have h2 := (dual_elim_branch_iff ih₂ C.dual .pos p).mpr (by simpa [Base.dual_dual] using hψ)
      simpa [Base.dual_dual] using baseSupports_atom_dual_iff.mp (hC.1 h1 h2)
  · intro h C hBC p
    have hC := h C.dual (Base.dual_mono hBC) p
    refine ⟨fun hφ hψ ↦ ?_, fun hφ hψ ↦ ?_⟩
    · have h1 : ∀ D, C.dual ⊆ D → baseSupports D .neg φ.dual → baseSupports D .neg (.atom p) := by
        simpa [Sign.dual_pos] using (dual_elim_branch_iff ih₁ C .pos p).mp hφ
      have h2 : ∀ D, C.dual ⊆ D → baseSupports D .neg ψ.dual → baseSupports D .neg (.atom p) := by
        simpa [Sign.dual_pos] using (dual_elim_branch_iff ih₂ C .pos p).mp hψ
      exact (baseSupports_atom_dual_iff (B := C) (s := .pos)).mpr (by simpa using hC.2 h1 h2)
    · have h1 : ∀ D, C.dual ⊆ D → baseSupports D .neg φ.dual → baseSupports D .pos (.atom p) := by
        simpa [Sign.dual_neg] using (dual_elim_branch_iff ih₁ C .neg p).mp hφ
      have h2 : ∀ D, C.dual ⊆ D → baseSupports D .neg ψ.dual → baseSupports D .pos (.atom p) := by
        simpa [Sign.dual_neg] using (dual_elim_branch_iff ih₂ C .neg p).mp hψ
      exact (baseSupports_atom_dual_iff (B := C) (s := .neg)).mpr (by simpa using hC.1 h1 h2)

private lemma baseSupports_pos_imp_dual_iff {At : Type u} {B : Base At} {φ ψ : Formula At}
    (ih₁ : ∀ {C : Base At} {s : Sign}, baseSupports C s φ ↔ baseSupports C.dual s.dual φ.dual)
    (ih₂ : ∀ {C : Base At} {s : Sign}, baseSupports C s ψ ↔ baseSupports C.dual s.dual ψ.dual) :
    baseSupports B .pos (φ.imp ψ) ↔ baseSupports B.dual .neg (φ.imp ψ).dual := by
  rw [baseSupports_pos_imp, Formula.dual_imp, baseSupports_neg_coimp]
  constructor
  · intro h C hBC hφ
    have hφ' : baseSupports C.dual .pos φ :=
      (ih₁ (C := C.dual) (s := .pos)).mpr (by simpa [Base.dual_dual] using hφ)
    have hψ' := h C.dual (Base.dual_subset_iff.mp hBC) hφ'
    simpa [Base.dual_dual] using (ih₂ (C := C.dual) (s := .pos)).mp hψ'
  · intro h C hBC hφ
    have hφ' : baseSupports C.dual .neg φ.dual := by
      simpa [Sign.dual_pos] using (ih₁ (C := C) (s := .pos)).mp hφ
    have hψ' := h C.dual (Base.dual_mono hBC) hφ'
    exact (ih₂ (C := C) (s := .pos)).mpr (by simpa [Sign.dual_pos] using hψ')

/-- Weak bilateral semantic harmony: a base `B` supports a formula `φ` with polarity `s` if and
only if its dual base `B.dual` supports `φ.dual` with dual polarity `s.dual`. -/
theorem baseSupports_dual_iff {At : Type u} {B : Base At} {s : Sign} {φ : Formula At} :
    baseSupports B s φ ↔ baseSupports B.dual s.dual φ.dual := by
  induction φ generalizing B s with
  | atom p => simpa [Formula.dual_atom] using baseSupports_atom_dual_iff
  | bot =>
    cases s with
    | pos =>
      simp only [Formula.dual_bot, Sign.dual_pos, baseSupports_pos_bot, baseSupports_neg_top]
      exact forall_congr' fun p ↦ (and_congr
        (by simpa [Sign.dual_pos] using AtomicDerives.dual_iff (s := .pos) (p := p))
        (by simpa [Sign.dual_neg] using AtomicDerives.dual_iff (s := .neg) (p := p))).trans
        and_comm
    | neg => simp
  | top =>
    cases s with
    | pos => simp
    | neg =>
      simp only [Formula.dual_top, Sign.dual_neg, baseSupports_neg_top, baseSupports_pos_bot]
      exact forall_congr' fun p ↦ (and_congr
        (by simpa [Sign.dual_pos] using AtomicDerives.dual_iff (s := .pos) (p := p))
        (by simpa [Sign.dual_neg] using AtomicDerives.dual_iff (s := .neg) (p := p))).trans
        and_comm
  | and φ ψ ih₁ ih₂ =>
    cases s with
    | pos =>
      simp only [Formula.dual_and, Sign.dual_pos, baseSupports_pos_and, baseSupports_neg_or]
      exact and_congr (by simpa [Sign.dual_pos] using ih₁ (B := B) (s := .pos))
        (by simpa [Sign.dual_pos] using ih₂ (B := B) (s := .pos))
    | neg =>
      have h := baseSupports_pos_or_dual_iff (B := B.dual)
        (dual_ih_of_ih ih₁) (dual_ih_of_ih ih₂)
      simpa [Formula.dual_and, Formula.dual_or, Formula.dual_dual, Base.dual_dual] using h.symm
  | or φ ψ ih₁ ih₂ =>
    cases s with
    | pos => simpa [Sign.dual_pos] using baseSupports_pos_or_dual_iff ih₁ ih₂
    | neg =>
      simp only [Formula.dual_or, Sign.dual_neg, baseSupports_neg_or, baseSupports_pos_and]
      exact and_congr (by simpa [Sign.dual_neg] using ih₁ (B := B) (s := .neg))
        (by simpa [Sign.dual_neg] using ih₂ (B := B) (s := .neg))
  | imp φ ψ ih₁ ih₂ =>
    cases s with
    | pos => simpa [Sign.dual_pos] using baseSupports_pos_imp_dual_iff ih₁ ih₂
    | neg =>
      simp only [Formula.dual_imp, Sign.dual_neg, baseSupports_neg_imp, baseSupports_pos_coimp]
      exact (and_congr (by simpa [Sign.dual_pos] using ih₁ (B := B) (s := .pos))
        (by simpa [Sign.dual_neg] using ih₂ (B := B) (s := .neg))).trans and_comm
  | coimp φ ψ ih₁ ih₂ =>
    cases s with
    | pos =>
      simp only [Formula.dual_coimp, Sign.dual_pos, baseSupports_pos_coimp, baseSupports_neg_imp]
      exact (and_congr (by simpa [Sign.dual_pos] using ih₁ (B := B) (s := .pos))
        (by simpa [Sign.dual_neg] using ih₂ (B := B) (s := .neg))).trans and_comm
    | neg =>
      have h := baseSupports_pos_imp_dual_iff (B := B.dual)
        (dual_ih_of_ih ih₂) (dual_ih_of_ih ih₁)
      simpa [Formula.dual_coimp, Formula.dual_imp, Formula.dual_dual, Base.dual_dual] using h.symm

/-- Forward direction of weak bilateral semantic harmony. -/
theorem baseSupports_dual {At : Type u} {B : Base At} {s : Sign} {φ : Formula At}
    (h : baseSupports B s φ) : baseSupports B.dual s.dual φ.dual :=
  baseSupports_dual_iff.mp h

/-- Forward direction of strong bilateral semantic harmony. -/
theorem baseEntails_dual {At : Type u} {B : Base At} {s : Sign}
    {Γ Δ : Set (Formula At)} {χ : Formula At}
    (h : baseEntails B s Γ Δ χ) :
    baseEntails B.dual s.dual (Formula.dualSet Δ) (Formula.dualSet Γ) χ.dual := by
  rw [baseEntails_iff]
  rw [baseEntails_iff] at h
  intro C hBC hΔ hΓ
  have hC : baseSupports C.dual s χ := by
    refine h C.dual (Base.dual_subset_iff.mp hBC) (fun φ hφ ↦ ?_) (fun ψ hψ ↦ ?_)
    · have hφ' : baseSupports C .neg φ.dual :=
        hΓ φ.dual (Formula.mem_dualSet_iff.mpr (by simpa using hφ))
      exact (baseSupports_dual_iff (B := C.dual) (s := .pos) (φ := φ)).mpr
        (by simpa [Base.dual_dual] using hφ')
    · have hψ' : baseSupports C .pos ψ.dual :=
        hΔ ψ.dual (Formula.mem_dualSet_iff.mpr (by simpa using hψ))
      exact (baseSupports_dual_iff (B := C.dual) (s := .neg) (φ := ψ)).mpr
        (by simpa [Base.dual_dual] using hψ')
  simpa [Base.dual_dual] using (baseSupports_dual_iff (B := C.dual) (s := s)).mp hC

/-- Strong bilateral semantic harmony: material entailment in a base `B` holds if and only if
the dualized entailment with swapped contexts holds in `B.dual`. -/
theorem baseEntails_dual_iff {At : Type u} {B : Base At} {s : Sign}
    {Γ Δ : Set (Formula At)} {χ : Formula At} :
    baseEntails B s Γ Δ χ ↔
      baseEntails B.dual s.dual (Formula.dualSet Δ) (Formula.dualSet Γ) χ.dual :=
  ⟨baseEntails_dual, fun h ↦ by simpa using baseEntails_dual h⟩

/-- Forward direction of global strong bilateral semantic harmony. -/
theorem besEntails_dual {At : Type u} {s : Sign}
    {Γ Δ : Set (Formula At)} {χ : Formula At}
    (h : besEntails s Γ Δ χ) :
    besEntails s.dual (Formula.dualSet Δ) (Formula.dualSet Γ) χ.dual := by
  rw [besEntails_iff]
  intro B
  simpa using baseEntails_dual (besEntails_iff.mp h B.dual)

/-- Global strong bilateral semantic harmony: logical bilateral entailment across all bases
respects duality of polarity, swapped contexts, and consequent formulas. -/
theorem besEntails_dual_iff {At : Type u} {s : Sign}
    {Γ Δ : Set (Formula At)} {χ : Formula At} :
    besEntails s Γ Δ χ ↔
      besEntails s.dual (Formula.dualSet Δ) (Formula.dualSet Γ) χ.dual :=
  ⟨besEntails_dual, fun h ↦ by simpa using besEntails_dual h⟩

/-- Forward direction of global weak bilateral semantic harmony. -/
theorem besValid_dual {At : Type u} {s : Sign} {φ : Formula At}
    (h : besValid s φ) : besValid s.dual φ.dual := by
  simpa [besValid_iff] using besEntails_dual (besValid_iff.mp h)

/-- Global weak bilateral semantic harmony: logical validity across all bases holds for `φ`
with polarity `s` if and only if it holds for `φ.dual` with polarity `s.dual`. -/
theorem besValid_dual_iff {At : Type u} {s : Sign} {φ : Formula At} :
    besValid s φ ↔ besValid s.dual φ.dual := by
  rw [besValid_iff, besValid_iff, besEntails_dual_iff, Formula.dualSet_empty]

end SemanticHarmony

/-! ### Syntactic Horizontal Duality -/

section SyntacticDuality

/-- Syntactic horizontal duality (horizontal inversion) for $\mathsf{N2Int}^*$ derivations:
any derivation of $\Gamma; \Delta \vdash^s \chi$ translates to a dual derivation of
$\Delta^{\mathbb{D}}; \Gamma^{\mathbb{D}} \vdash^{s^{\mathbb{D}}} \chi^{\mathbb{D}}$. -/
theorem nd2IntStarDerives_dual {At : Type u} {s : Sign}
    {Γ Δ : Set (Formula At)} {χ : Formula At}
    (h : ND2IntStarDerives s Γ Δ χ) :
    ND2IntStarDerives s.dual (Formula.dualSet Δ) (Formula.dualSet Γ) χ.dual := by
  induction h with
  | assumePos hm =>
    simpa [Sign.dual_pos] using ND2IntStarDerives.assumeNeg
      (Formula.mem_dualSet_iff.mpr (by simpa using hm))
  | assumeNeg hm =>
    simpa [Sign.dual_neg] using ND2IntStarDerives.assumePos
      (Formula.mem_dualSet_iff.mpr (by simpa using hm))
  | impIntroPos _ ih =>
    simpa [Sign.dual_pos, Formula.dual_imp] using
      ND2IntStarDerives.coimpIntroNeg (by simpa [Sign.dual_pos, Formula.dualSet_insert] using ih)
  | impElimPos _ _ ih₁ ih₂ =>
    simpa [Sign.dual_pos] using ND2IntStarDerives.coimpElimNeg
      (by simpa [Sign.dual_pos, Formula.dual_imp] using ih₁)
      (by simpa [Sign.dual_pos] using ih₂)
  | orIntroPosL _ ih =>
    simpa [Sign.dual_pos, Formula.dual_or] using
      ND2IntStarDerives.andIntroNegL (by simpa [Sign.dual_pos] using ih)
  | orIntroPosR _ ih =>
    simpa [Sign.dual_pos, Formula.dual_or] using
      ND2IntStarDerives.andIntroNegR (by simpa [Sign.dual_pos] using ih)
  | orElimPos _ _ _ ih₁ ih₂ ih₃ =>
    exact ND2IntStarDerives.andElimNeg
      (by simpa [Sign.dual_pos, Formula.dual_or] using ih₁)
      (by simpa [Formula.dualSet_insert] using ih₂)
      (by simpa [Formula.dualSet_insert] using ih₃)
  | andIntroPos _ _ ih₁ ih₂ =>
    simpa [Sign.dual_pos, Formula.dual_and] using ND2IntStarDerives.orIntroNeg
      (by simpa [Sign.dual_pos] using ih₁) (by simpa [Sign.dual_pos] using ih₂)
  | andElimPosL _ ih =>
    simpa [Sign.dual_pos] using ND2IntStarDerives.orElimNegL
      (by simpa [Sign.dual_pos, Formula.dual_and] using ih)
  | andElimPosR _ ih =>
    simpa [Sign.dual_pos] using ND2IntStarDerives.orElimNegR
      (by simpa [Sign.dual_pos, Formula.dual_and] using ih)
  | coimpIntroPos _ _ ih₁ ih₂ =>
    simpa [Sign.dual_pos, Formula.dual_coimp] using ND2IntStarDerives.impIntroNeg
      (by simpa [Sign.dual_neg] using ih₂) (by simpa [Sign.dual_pos] using ih₁)
  | coimpElimPosL _ ih =>
    simpa [Sign.dual_pos] using ND2IntStarDerives.impElimNegR
      (by simpa [Sign.dual_pos, Formula.dual_coimp] using ih)
  | coimpElimPosR _ ih =>
    simpa [Sign.dual_pos] using ND2IntStarDerives.impElimNegL
      (by simpa [Sign.dual_pos, Formula.dual_coimp] using ih)
  | botElimPos _ ih =>
    exact ND2IntStarDerives.topElimNeg (by simpa [Sign.dual_pos, Formula.dual_bot] using ih)
  | topIntroPos =>
    simpa [Sign.dual_pos, Formula.dual_top] using ND2IntStarDerives.botIntroNeg
  | coimpIntroNeg _ ih =>
    simpa [Sign.dual_neg, Formula.dual_coimp] using
      ND2IntStarDerives.impIntroPos (by simpa [Sign.dual_neg, Formula.dualSet_insert] using ih)
  | coimpElimNeg _ _ ih₁ ih₂ =>
    simpa [Sign.dual_neg] using ND2IntStarDerives.impElimPos
      (by simpa [Sign.dual_neg, Formula.dual_coimp] using ih₁)
      (by simpa [Sign.dual_neg] using ih₂)
  | andIntroNegL _ ih =>
    simpa [Sign.dual_neg, Formula.dual_and] using
      ND2IntStarDerives.orIntroPosL (by simpa [Sign.dual_neg] using ih)
  | andIntroNegR _ ih =>
    simpa [Sign.dual_neg, Formula.dual_and] using
      ND2IntStarDerives.orIntroPosR (by simpa [Sign.dual_neg] using ih)
  | andElimNeg _ _ _ ih₁ ih₂ ih₃ =>
    exact ND2IntStarDerives.orElimPos
      (by simpa [Sign.dual_neg, Formula.dual_and] using ih₁)
      (by simpa [Formula.dualSet_insert] using ih₂)
      (by simpa [Formula.dualSet_insert] using ih₃)
  | orIntroNeg _ _ ih₁ ih₂ =>
    simpa [Sign.dual_neg, Formula.dual_or] using ND2IntStarDerives.andIntroPos
      (by simpa [Sign.dual_neg] using ih₁) (by simpa [Sign.dual_neg] using ih₂)
  | orElimNegL _ ih =>
    simpa [Sign.dual_neg] using ND2IntStarDerives.andElimPosL
      (by simpa [Sign.dual_neg, Formula.dual_or] using ih)
  | orElimNegR _ ih =>
    simpa [Sign.dual_neg] using ND2IntStarDerives.andElimPosR
      (by simpa [Sign.dual_neg, Formula.dual_or] using ih)
  | impIntroNeg _ _ ih₁ ih₂ =>
    simpa [Sign.dual_neg, Formula.dual_imp] using ND2IntStarDerives.coimpIntroPos
      (by simpa [Sign.dual_neg] using ih₂) (by simpa [Sign.dual_pos] using ih₁)
  | impElimNegL _ ih =>
    simpa [Sign.dual_neg] using ND2IntStarDerives.coimpElimPosR
      (by simpa [Sign.dual_neg, Formula.dual_imp] using ih)
  | impElimNegR _ ih =>
    simpa [Sign.dual_neg] using ND2IntStarDerives.coimpElimPosL
      (by simpa [Sign.dual_neg, Formula.dual_imp] using ih)
  | topElimNeg _ ih =>
    exact ND2IntStarDerives.botElimPos (by simpa [Sign.dual_neg, Formula.dual_top] using ih)
  | botIntroNeg =>
    simpa [Sign.dual_neg, Formula.dual_bot] using ND2IntStarDerives.topIntroPos

/-- Horizontal inversion equivalence for $\mathsf{N2Int}^*$ derivability. -/
theorem nd2IntStarDerives_dual_iff {At : Type u} {s : Sign}
    {Γ Δ : Set (Formula At)} {χ : Formula At} :
    ND2IntStarDerives s Γ Δ χ ↔
      ND2IntStarDerives s.dual (Formula.dualSet Δ) (Formula.dualSet Γ) χ.dual :=
  ⟨nd2IntStarDerives_dual, fun h ↦ by simpa using nd2IntStarDerives_dual h⟩

/-- Syntactic horizontal duality for $\mathsf{N2Int}$ derivations. -/
theorem nd2IntDerives_dual {At : Type u} {s : Sign}
    {Γ Δ : Set (Formula At)} {χ : Formula At}
    (h : ND2IntDerives s Γ Δ χ) :
    ND2IntDerives s.dual (Formula.dualSet Δ) (Formula.dualSet Γ) χ.dual :=
  (nd2IntStarDerives_dual h.toStar).toBase

/-- Horizontal inversion equivalence for $\mathsf{N2Int}$ derivability. -/
theorem nd2IntDerives_dual_iff {At : Type u} {s : Sign}
    {Γ Δ : Set (Formula At)} {χ : Formula At} :
    ND2IntDerives s Γ Δ χ ↔
      ND2IntDerives s.dual (Formula.dualSet Δ) (Formula.dualSet Γ) χ.dual := by
  rw [nd2IntDerives_iff_nd2IntStarDerives, nd2IntDerives_iff_nd2IntStarDerives,
    nd2IntStarDerives_dual_iff]

end SyntacticDuality

/-! ### Running-Example Duality Sanity Checks -/

section SanityChecks

/-- Duality sanity check on `exampleBase`: `exampleBase.dual` negatively supports `s` (`3`). -/
theorem exampleBase_dual_supports_neg_s :
    baseSupports exampleBase.dual .neg (.atom 3) := by
  simpa [Sign.dual_pos] using baseSupports_atom_dual_iff.mp exampleBase_supports_pos_s

/-- Duality sanity check on `exampleBase`: `exampleBase.dual` does not positively support
`r` (`2`). -/
theorem not_exampleBase_dual_supports_pos_r :
    ¬ baseSupports exampleBase.dual .pos (.atom 2) :=
  fun h ↦ not_exampleBase_supports_neg_r
    ((baseSupports_atom_dual_iff (B := exampleBase) (s := .neg) (p := 2)).mpr
      (by simpa [Sign.dual_neg] using h))

/-- Duality sanity check on `exampleBase`: `{q}; ∅ ⊩^+ r` (`1` proving `2`) holds materially in
`exampleBase.dual`. -/
theorem exampleBase_dual_entails_pos_r :
    baseEntails exampleBase.dual .pos {.atom 1} ∅ (.atom 2) := by
  simpa using baseEntails_dual_iff.mp exampleBase_entails_neg_r

end SanityChecks

end Papers.arxiv_2505_01593
