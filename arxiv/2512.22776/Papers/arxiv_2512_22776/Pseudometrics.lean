module

public import Papers.arxiv_2512_22776.Distortions

/-!
# Restricted, Continuous, and Classical Gromov–Hausdorff Pseudometrics

Formalization of class-restricted, unrestricted, modified, and continuous Gromov–Hausdorff
pseudometrics and their correspondence and isometric-embedding characterizations from Sections 2 and
4 of Bogatyĭ–Reznichenko–Tuzhilin, *Surjective Mappings in the Hyers–Ulam
Theorem and the Gromov–Hausdorff Distance* (`arXiv:2512.22776`,
`ghm-10english.tex`, staged `2025-12-28`).

We work natively in `[0, ∞]` (`ℝ≥0∞`) over arbitrary `PseudoEMetricSpace` and `EMetricSpace`
carriers under standard Lean axioms and bridge to `PaperLib.Topology.MetricSpace.Correspondence`
and `GromovHausdorff.ghDist`.

## Main declarations

- **Class-restricted, standard, and continuous GH distances (Section 4)**:
  `Papers.arxiv_2512_22776.eghDistClass`, `Papers.arxiv_2512_22776.emghDistClass`,
  `Papers.arxiv_2512_22776.eghDist`, `Papers.arxiv_2512_22776.emghDist`,
  `Papers.arxiv_2512_22776.contMaps`, `Papers.arxiv_2512_22776.contPairFamily`,
  `Papers.arxiv_2512_22776.eghDistCont`, `Papers.arxiv_2512_22776.emghDistCont`,
  and Proposition `\ref{prop:dgh-leq}` monotonicity and comparison inequalities.
- **Characterizations and GH realizations (Section 2)**:
  `Papers.arxiv_2512_22776.eghDist_eq_half_iInf_correspondence`,
  `Papers.arxiv_2512_22776.eghDist_triangle`,
  `Papers.arxiv_2512_22776.eghDist_eq_iInf_isometry_hausdorffEDist`,
  `Papers.arxiv_2512_22776.eghDist_eq_correspondenceEGHDist`,
  `Papers.arxiv_2512_22776.eghDist_eq_ofReal_ghDist`, and
  `Papers.arxiv_2512_22776.ghDist_eq_toReal_eghDist`.

## Source correspondence

- Section 2 (`ghm-10english.tex`, lines 130–180): `eghDist`,
  `eghDist_eq_half_iInf_correspondence`, `eghDist_eq_iInf_isometry_hausdorffEDist`,
  `eghDist_eq_correspondenceEGHDist`, `eghDist_eq_ofReal_ghDist`, `ghDist_eq_toReal_eghDist`.
- Section 4 (`\label{sec:pmcms}`, `ghm-10english.tex`, lines 258–290): `eghDistClass`,
  `emghDistClass`, Proposition `\ref{prop:dgh-leq}`, `emghDist` `(eq:d6)`, `contMaps`,
  `contPairFamily`, `eghDistCont` `(eq:d5)`, `emghDistCont`, and comparison inequalities.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2512_22776

open Metric GromovHausdorff
open scoped ENNReal NNReal

section ClassDistances

variable (X Y : Type*) [PseudoEMetricSpace X] [PseudoEMetricSpace Y]

/-- Extended Gromov–Hausdorff distance between $X$ and $Y$ restricted to a family
$\mathcal{F} \subseteq Y^X \times X^Y$. -/
noncomputable def eghDistClass (ℱ : Set ((X → Y) × (Y → X))) : ℝ≥0∞ :=
  ⨅ p ∈ ℱ, eghDistPair p.1 p.2

theorem eghDistClass_def (ℱ : Set ((X → Y) × (Y → X))) :
    eghDistClass X Y ℱ = ⨅ p ∈ ℱ, eghDistPair p.1 p.2 := by rfl

/-- Modified extended Gromov–Hausdorff distance between $X$ and $Y$ restricted to a family
$\mathcal{F} \subseteq Y^X \times X^Y$. -/
noncomputable def emghDistClass (ℱ : Set ((X → Y) × (Y → X))) : ℝ≥0∞ :=
  ⨅ p ∈ ℱ, emghDistPair p.1 p.2

theorem emghDistClass_def (ℱ : Set ((X → Y) × (Y → X))) :
    emghDistClass X Y ℱ = ⨅ p ∈ ℱ, emghDistPair p.1 p.2 := by rfl

variable {X Y}

theorem eghDistClass_le {ℱ : Set ((X → Y) × (Y → X))} {p : (X → Y) × (Y → X)} (hp : p ∈ ℱ) :
    eghDistClass X Y ℱ ≤ eghDistPair p.1 p.2 :=
  biInf_le (fun q : (X → Y) × (Y → X) ↦ eghDistPair q.1 q.2) hp

theorem le_eghDistClass_iff {ℱ : Set ((X → Y) × (Y → X))} {c : ℝ≥0∞} :
    c ≤ eghDistClass X Y ℱ ↔ ∀ p ∈ ℱ, c ≤ eghDistPair p.1 p.2 := by
  simp only [eghDistClass_def, le_iInf_iff]

theorem emghDistClass_le {ℱ : Set ((X → Y) × (Y → X))} {p : (X → Y) × (Y → X)} (hp : p ∈ ℱ) :
    emghDistClass X Y ℱ ≤ emghDistPair p.1 p.2 :=
  biInf_le (fun q : (X → Y) × (Y → X) ↦ emghDistPair q.1 q.2) hp

theorem le_emghDistClass_iff {ℱ : Set ((X → Y) × (Y → X))} {c : ℝ≥0∞} :
    c ≤ emghDistClass X Y ℱ ↔ ∀ p ∈ ℱ, c ≤ emghDistPair p.1 p.2 := by
  simp only [emghDistClass_def, le_iInf_iff]

/-- Modified restricted GH distance never exceeds restricted GH distance:
$md_{GH}(X, Y; \mathcal{F}) \le d_{GH}(X, Y; \mathcal{F})$. -/
theorem emghDistClass_le_eghDistClass (ℱ : Set ((X → Y) × (Y → X))) :
    emghDistClass X Y ℱ ≤ eghDistClass X Y ℱ :=
  iInf₂_mono fun p _ ↦ emghDistPair_le_eghDistPair p.1 p.2

/-- Restricted GH distance is antitone in the pair family $\mathcal{F}$. -/
theorem eghDistClass_antitone : Antitone (eghDistClass X Y) :=
  fun _ _ hsub ↦ le_iInf₂_iff.mpr fun _ hp ↦ eghDistClass_le (hsub hp)

/-- Modified restricted GH distance is antitone in the pair family $\mathcal{F}$. -/
theorem emghDistClass_antitone : Antitone (emghDistClass X Y) :=
  fun _ _ hsub ↦ le_iInf₂_iff.mpr fun _ hp ↦ emghDistClass_le (hsub hp)

variable (X Y)

/-- Extended Gromov–Hausdorff distance $d_{GH}(X, Y) = d_{GH}(X, Y; Y^X \times X^Y)$. -/
noncomputable def eghDist : ℝ≥0∞ := eghDistClass X Y Set.univ

theorem eghDist_def : eghDist X Y = eghDistClass X Y Set.univ := by rfl

/-- Modified extended Gromov–Hausdorff distance
$md_{GH}(X, Y) = md_{GH}(X, Y; Y^X \times X^Y)$. -/
noncomputable def emghDist : ℝ≥0∞ := emghDistClass X Y Set.univ

theorem emghDist_def : emghDist X Y = emghDistClass X Y Set.univ := by rfl

/-- Unconstrained infimum expression for `Papers.arxiv_2512_22776.eghDist`. -/
theorem eghDist_eq_iInf : eghDist X Y = ⨅ (f : X → Y) (g : Y → X), eghDistPair f g := by
  simp only [eghDist_def, eghDistClass_def, Set.mem_univ, iInf_pos, iInf_prod]

/-- Unconstrained infimum expression for `Papers.arxiv_2512_22776.emghDist`. -/
theorem emghDist_eq_iInf : emghDist X Y = ⨅ (f : X → Y) (g : Y → X), emghDistPair f g := by
  simp only [emghDist_def, emghDistClass_def, Set.mem_univ, iInf_pos, iInf_prod]

variable {X Y}

theorem eghDist_le (f : X → Y) (g : Y → X) : eghDist X Y ≤ eghDistPair f g :=
  eghDistClass_le (p := (f, g)) (Set.mem_univ _)

theorem emghDist_le (f : X → Y) (g : Y → X) : emghDist X Y ≤ emghDistPair f g :=
  emghDistClass_le (p := (f, g)) (Set.mem_univ _)

end ClassDistances

@[simp]
theorem eghDist_self (X : Type*) [PseudoEMetricSpace X] : eghDist X X = 0 :=
  nonpos_iff_eq_zero.mp ((eghDist_le id id).trans (eghDistPair_id X).le)

@[simp]
theorem emghDist_self (X : Type*) [PseudoEMetricSpace X] : emghDist X X = 0 :=
  nonpos_iff_eq_zero.mp ((emghDist_le id id).trans (emghDistPair_id X).le)

private lemma iInf_pair_comm_le {α β : Type*} (F : α → β → ℝ≥0∞) (G : β → α → ℝ≥0∞)
    (h : ∀ a b, G b a = F a b) : (⨅ a, ⨅ b, F a b) ≤ ⨅ b, ⨅ a, G b a :=
  le_iInf₂ fun b a ↦ (h a b).symm ▸
    (iInf_le (fun a' : α ↦ ⨅ b' : β, F a' b') a).trans (iInf_le (fun b' : β ↦ F a b') b)

/-- Symmetry of `Papers.arxiv_2512_22776.eghDist`. -/
theorem eghDist_comm (X Y : Type*) [PseudoEMetricSpace X] [PseudoEMetricSpace Y] :
    eghDist X Y = eghDist Y X := by
  rw [eghDist_eq_iInf, eghDist_eq_iInf]
  exact le_antisymm
    (iInf_pair_comm_le eghDistPair eghDistPair fun _ _ ↦ eghDistPair_comm _ _)
    (iInf_pair_comm_le eghDistPair eghDistPair fun _ _ ↦ eghDistPair_comm _ _)

/-- Symmetry of `Papers.arxiv_2512_22776.emghDist`. -/
theorem emghDist_comm (X Y : Type*) [PseudoEMetricSpace X] [PseudoEMetricSpace Y] :
    emghDist X Y = emghDist Y X := by
  rw [emghDist_eq_iInf, emghDist_eq_iInf]
  exact le_antisymm
    (iInf_pair_comm_le emghDistPair emghDistPair fun _ _ ↦ emghDistPair_comm _ _)
    (iInf_pair_comm_le emghDistPair emghDistPair fun _ _ ↦ emghDistPair_comm _ _)

section ClassDistances

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]

/-- Set $\mathcal{M}_c(X, Y)$ of continuous maps from $X$ to $Y$. -/
def contMaps (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] : Set (X → Y) :=
  {f | Continuous f}

theorem contMaps_def (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    contMaps X Y = {f | Continuous f} := by rfl

@[simp, grind =]
theorem mem_contMaps_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} :
    f ∈ contMaps X Y ↔ Continuous f := by rfl

/-- Set $\mathcal{F}_c(X, Y) = \mathcal{M}_c(X, Y) \times \mathcal{M}_c(Y, X)$ of continuous
map pairs. -/
def contPairFamily (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    Set ((X → Y) × (Y → X)) :=
  contMaps X Y ×ˢ contMaps Y X

theorem contPairFamily_def (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    contPairFamily X Y = contMaps X Y ×ˢ contMaps Y X := by rfl

@[simp, grind =]
theorem mem_contPairFamily_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {p : (X → Y) × (Y → X)} :
    p ∈ contPairFamily X Y ↔ Continuous p.1 ∧ Continuous p.2 := by rfl

variable (X Y)

/-- Continuous Gromov–Hausdorff distance $d_{GH}^c(X, Y) = d_{GH}(X, Y; \mathcal{F}_c(X, Y))$. -/
noncomputable def eghDistCont : ℝ≥0∞ := eghDistClass X Y (contPairFamily X Y)

theorem eghDistCont_def : eghDistCont X Y = eghDistClass X Y (contPairFamily X Y) := by rfl

/-- Modified continuous Gromov–Hausdorff distance
$md_{GH}^c(X, Y) = md_{GH}(X, Y; \mathcal{F}_c(X, Y))$. -/
noncomputable def emghDistCont : ℝ≥0∞ := emghDistClass X Y (contPairFamily X Y)

theorem emghDistCont_def : emghDistCont X Y = emghDistClass X Y (contPairFamily X Y) := by rfl

private lemma iInf_contPairFamily_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {F : (X → Y) → (Y → X) → ℝ≥0∞} :
    (⨅ p ∈ contPairFamily X Y, F p.1 p.2) = ⨅ (f : C(X, Y)) (g : C(Y, X)), F f g :=
  le_antisymm
    (le_iInf₂ fun f g ↦ biInf_le (fun p : (X → Y) × (Y → X) ↦ F p.1 p.2)
      (i := ((f : X → Y), (g : Y → X))) (mem_contPairFamily_iff.mpr ⟨f.continuous, g.continuous⟩))
    (le_iInf₂ fun p hp ↦
      iInf₂_le (f := fun (f : C(X, Y)) (g : C(Y, X)) ↦ F f g) ⟨p.1, hp.1⟩ ⟨p.2, hp.2⟩)

/-- Infimum formulation of `Papers.arxiv_2512_22776.eghDistCont` over `C(X, Y)` and
`C(Y, X)`. -/
theorem eghDistCont_eq_iInf_continuousMap :
    eghDistCont X Y = ⨅ (f : C(X, Y)) (g : C(Y, X)), eghDistPair f g := by
  rw [eghDistCont_def, eghDistClass_def]; exact iInf_contPairFamily_eq

/-- Infimum formulation of `Papers.arxiv_2512_22776.emghDistCont` over `C(X, Y)` and
`C(Y, X)`. -/
theorem emghDistCont_eq_iInf_continuousMap :
    emghDistCont X Y = ⨅ (f : C(X, Y)) (g : C(Y, X)), emghDistPair f g := by
  rw [emghDistCont_def, emghDistClass_def]; exact iInf_contPairFamily_eq

/-- $md_{GH}(X, Y) \le d_{GH}(X, Y)$. -/
theorem emghDist_le_eghDist : emghDist X Y ≤ eghDist X Y := emghDistClass_le_eghDistClass _

/-- $d_{GH}(X, Y) \le d_{GH}^c(X, Y)$. -/
theorem eghDist_le_eghDistCont : eghDist X Y ≤ eghDistCont X Y :=
  eghDistClass_antitone (Set.subset_univ _)

/-- $md_{GH}(X, Y) \le md_{GH}^c(X, Y)$. -/
theorem emghDist_le_emghDistCont : emghDist X Y ≤ emghDistCont X Y :=
  emghDistClass_antitone (Set.subset_univ _)

/-- $md_{GH}^c(X, Y) \le d_{GH}^c(X, Y)$. -/
theorem emghDistCont_le_eghDistCont : emghDistCont X Y ≤ eghDistCont X Y :=
  emghDistClass_le_eghDistClass _

end ClassDistances

section Characterizations

/-- Correspondence characterization of `Papers.arxiv_2512_22776.eghDist`:
$d_{GH}(X, Y) = \frac{1}{2}\inf\{\mathrm{edis}(R) : R\text{ correspondence}\}$. -/
theorem eghDist_eq_half_iInf_correspondence (X Y : Type*)
    [PseudoEMetricSpace X] [PseudoEMetricSpace Y] :
    eghDist X Y = (⨅ (R : Set (X × Y)) (_ : IsCorrespondence R), eRelEDistortion R) / 2 := by
  classical
  rw [eghDist_eq_iInf]
  have hdiv :
      (⨅ (f : X → Y) (g : Y → X), eghDistPair f g) =
        (⨅ (f : X → Y) (g : Y → X),
          max (emetricDistortion f) (max (emetricCodistortion f g) (emetricDistortion g))) / 2 := by
    simp only [eghDistPair_def, ← ENNReal.iInf_div_of_ne two_ne_zero ENNReal.ofNat_ne_top]
  rw [hdiv]
  congr 1
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun R hR ↦ ?_
    obtain ⟨f, g, hfg⟩ := isCorrespondence_iff_exists_graphs.mp hR
    refine iInf₂_le_of_le f g (max_le ?_ (max_le ?_ ?_))
    · rw [← eRelEDistortion_graphSet f]
      exact eRelEDistortion_mono (Set.subset_union_left.trans hfg)
    · rw [← eRelECodistortion_graphSet_invGraphSet f g]
      exact (eRelEDistortion_union (graphSet f) (invGraphSet g) ▸
        le_max_of_le_right (le_max_left _ _)).trans (eRelEDistortion_mono hfg)
    · rw [← eRelEDistortion_invGraphSet g]
      exact eRelEDistortion_mono (Set.subset_union_right.trans hfg)
  · refine le_iInf₂ fun f g ↦ iInf₂_le_of_le (graphSet f ∪ invGraphSet g)
      (isCorrespondence_graphSet_union_invGraphSet f g) ?_
    rw [eRelEDistortion_union, eRelEDistortion_graphSet, eRelECodistortion_graphSet_invGraphSet,
      eRelEDistortion_invGraphSet]

private lemma iInf_correspondence_eq_subtype {X Y : Type*}
    [PseudoEMetricSpace X] [PseudoEMetricSpace Y] :
    (⨅ (R : Set (X × Y)) (_ : IsCorrespondence R), eRelEDistortion R) =
      ⨅ R : {R : Set (X × Y) // IsCorrespondence R}, eRelEDistortion R.1 :=
  le_antisymm (le_iInf fun R ↦ iInf₂_le R.1 R.2) (le_iInf₂ fun R hR ↦
    iInf_le (fun R : {R : Set (X × Y) // IsCorrespondence R} ↦ eRelEDistortion R.1) ⟨R, hR⟩)

/-- Triangle inequality for `Papers.arxiv_2512_22776.eghDist` on arbitrary pseudoemetric
spaces. -/
theorem eghDist_triangle (X Y Z : Type*) [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    [PseudoEMetricSpace Z] :
    eghDist X Z ≤ eghDist X Y + eghDist Y Z := by
  rw [eghDist_eq_half_iInf_correspondence, eghDist_eq_half_iInf_correspondence,
    eghDist_eq_half_iInf_correspondence, ← ENNReal.add_div]
  gcongr
  by_cases hXY : ∃ R : Set (X × Y), IsCorrespondence R
  · by_cases hYZ : ∃ S : Set (Y × Z), IsCorrespondence S
    · obtain ⟨R₀, hR₀⟩ := hXY; obtain ⟨S₀, hS₀⟩ := hYZ
      let _ : Nonempty {R : Set (X × Y) // IsCorrespondence R} := ⟨⟨R₀, hR₀⟩⟩
      let _ : Nonempty {S : Set (Y × Z) // IsCorrespondence S} := ⟨⟨S₀, hS₀⟩⟩
      rw [iInf_correspondence_eq_subtype (X := X) (Y := Y),
        iInf_correspondence_eq_subtype (X := Y) (Y := Z), ENNReal.iInf_add]
      refine le_iInf fun R ↦ ?_
      rw [ENNReal.add_iInf]
      exact le_iInf fun S ↦ iInf₂_le_of_le (SetRel.comp R.1 S.1) (R.2.comp S.2)
        (eRelEDistortion_comp_le R.1 S.1)
    · push Not at hYZ
      have htop : (⨅ (S : Set (Y × Z)) (_ : IsCorrespondence S), eRelEDistortion S) = ⊤ :=
        iInf_eq_top.mpr fun S ↦ iInf_eq_top.mpr fun hS ↦ (hYZ S hS).elim
      rw [htop, add_top]; exact le_top
  · push Not at hXY
    have htop : (⨅ (R : Set (X × Y)) (_ : IsCorrespondence R), eRelEDistortion R) = ⊤ :=
      iInf_eq_top.mpr fun R ↦ iInf_eq_top.mpr fun hR ↦ (hXY R hR).elim
    rw [htop, top_add]; exact le_top

section Embeddings

universe u v

private lemma edist_sub_edist_le_two_mul {Z : Type*} [PseudoEMetricSpace Z]
    {u₁ u₂ v₁ v₂ : Z} {r : ℝ≥0∞} (h₁ : edist u₁ v₁ ≤ r) (h₂ : edist u₂ v₂ ≤ r) :
    edist v₁ v₂ - edist u₁ u₂ ≤ 2 * r := by
  refine tsub_le_iff_left.mpr ?_
  calc
    edist v₁ v₂ ≤ edist v₁ u₁ + edist u₁ u₂ + edist u₂ v₂ := edist_triangle4 _ _ _ _
    _ = edist u₁ u₂ + (edist u₁ v₁ + edist u₂ v₂) := by rw [edist_comm v₁ u₁]; ac_rfl
    _ ≤ edist u₁ u₂ + (r + r) := by gcongr
    _ = edist u₁ u₂ + 2 * r := by rw [two_mul]

private lemma emetricPair_le_of_hausdorffEDist_lt {X : Type u} {Y : Type v} {Z : Type (max u v)}
    [PseudoEMetricSpace X] [PseudoEMetricSpace Y] [EMetricSpace Z]
    {Φ : X → Z} {Ψ : Y → Z} (hΦ : Isometry Φ) (hΨ : Isometry Ψ)
    {r : ℝ≥0∞} (hr : hausdorffEDist (Set.range Φ) (Set.range Ψ) < r) :
    eghDist X Y ≤ r := by
  classical
  have hf_ex : ∀ x : X, ∃ y : Y, edist (Φ x) (Ψ y) < r := fun x ↦ by
    obtain ⟨z, ⟨y, rfl⟩, hxy⟩ := exists_edist_lt_of_hausdorffEDist_lt (Set.mem_range_self x) hr
    exact ⟨y, hxy⟩
  have hg_ex : ∀ y : Y, ∃ x : X, edist (Ψ y) (Φ x) < r := fun y ↦ by
    have hr' : hausdorffEDist (Set.range Ψ) (Set.range Φ) < r := by rwa [hausdorffEDist_comm]
    obtain ⟨z, ⟨x, rfl⟩, hyx⟩ := exists_edist_lt_of_hausdorffEDist_lt (Set.mem_range_self y) hr'
    exact ⟨x, hyx⟩
  let f : X → Y := fun x ↦ (hf_ex x).choose
  let g : Y → X := fun y ↦ (hg_ex y).choose
  have hf : ∀ x : X, edist (Φ x) (Ψ (f x)) ≤ r := fun x ↦ (hf_ex x).choose_spec.le
  have hg : ∀ y : Y, edist (Ψ y) (Φ (g y)) ≤ r := fun y ↦ (hg_ex y).choose_spec.le
  refine (eghDist_le f g).trans ?_
  rw [eghDistPair_def]
  have hf_dis : emetricDistortion f ≤ 2 * r := emetricDistortion_le_iff.mpr fun x x' ↦ max_le
    (by rw [← hΨ, ← hΦ]; exact edist_sub_edist_le_two_mul (hf x) (hf x'))
    (by
      rw [← hΦ, ← hΨ]
      exact edist_sub_edist_le_two_mul
        (edist_comm (Φ x) (Ψ (f x)) ▸ hf x) (edist_comm (Φ x') (Ψ (f x')) ▸ hf x'))
  have hg_dis : emetricDistortion g ≤ 2 * r := emetricDistortion_le_iff.mpr fun y y' ↦ max_le
    (by rw [← hΦ, ← hΨ]; exact edist_sub_edist_le_two_mul (hg y) (hg y'))
    (by
      rw [← hΨ, ← hΦ]
      exact edist_sub_edist_le_two_mul
        (edist_comm (Ψ y) (Φ (g y)) ▸ hg y) (edist_comm (Ψ y') (Φ (g y')) ▸ hg y'))
  have hfg_codis : emetricCodistortion f g ≤ 2 * r :=
    emetricCodistortion_le_iff.mpr fun x y ↦ max_le
      (by
        rw [← hΨ, ← hΦ]
        exact edist_sub_edist_le_two_mul (hf x) (edist_comm (Ψ y) (Φ (g y)) ▸ hg y))
      (by
        rw [← hΦ, ← hΨ]
        exact edist_sub_edist_le_two_mul (edist_comm (Φ x) (Ψ (f x)) ▸ hf x) (hg y))
  calc
    (max (emetricDistortion f) (max (emetricCodistortion f g) (emetricDistortion g))) / 2
      ≤ (2 * r) / 2 := by gcongr; exact max_le hf_dis (max_le hfg_codis hg_dis)
    _ = r := by rw [mul_comm, ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]

private lemma edist_le_shifted_sum {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {x x' p₁ q₁ : X} {y p₂ q₂ : Y} {d ε : ℝ≥0∞} (hpq : edist p₁ q₁ - edist p₂ q₂ ≤ 2 * d) :
    edist x x' ≤ (edist x p₁ + (d + ε) + edist p₂ y) + (edist x' q₁ + (d + ε) + edist q₂ y) := by
  have h1 : edist p₁ q₁ ≤ edist p₂ q₂ + 2 * d := tsub_le_iff_left.mp hpq
  calc
    edist x x' ≤ edist x p₁ + edist p₁ q₁ + edist q₁ x' := edist_triangle4 x p₁ q₁ x'
    _ ≤ edist x p₁ + (edist p₂ q₂ + 2 * d) + edist x' q₁ := by
      rw [edist_comm q₁ x']; gcongr
    _ ≤ edist x p₁ + ((edist p₂ y + edist y q₂) + (d + ε + (d + ε))) + edist x' q₁ := by
      gcongr
      · exact edist_triangle p₂ y q₂
      · rw [two_mul]; exact add_le_add le_self_add le_self_add
    _ = (edist x p₁ + (d + ε) + edist p₂ y) + (edist x' q₁ + (d + ε) + edist q₂ y) := by
      rw [edist_comm y q₂]; ac_rfl

private structure IsMetricCoupling {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (k : X → Y → ℝ≥0∞) : Prop where
  tri_left : ∀ x x' y, k x y ≤ edist x x' + k x' y
  tri_right : ∀ x y y', k x y ≤ k x y' + edist y' y
  edist_left : ∀ x x' y, edist x x' ≤ k x y + k x' y
  edist_right : ∀ x y y', edist y y' ≤ k x y + k x y'

private lemma isMetricCoupling_top {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] :
    IsMetricCoupling (fun (_ : X) (_ : Y) ↦ (⊤ : ℝ≥0∞)) :=
  ⟨fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩

@[instance_reducible]
private noncomputable def IsMetricCoupling.pseudoEMetricSpace {X : Type u} {Y : Type v}
    [PseudoEMetricSpace X] [PseudoEMetricSpace Y] {k : X → Y → ℝ≥0∞}
    (hk : IsMetricCoupling k) : PseudoEMetricSpace (X ⊕ Y) where
  edist
    | .inl x, .inl x' => edist x x'
    | .inl x, .inr y => k x y
    | .inr y, .inl x => k x y
    | .inr y, .inr y' => edist y y'
  edist_self
    | .inl x => edist_self x
    | .inr y => edist_self y
  edist_comm
    | .inl x, .inl x' => edist_comm x x'
    | .inl _, .inr _ => rfl
    | .inr _, .inl _ => rfl
    | .inr y, .inr y' => edist_comm y y'
  edist_triangle
    | .inl x, .inl x', .inl x'' => edist_triangle x x' x''
    | .inl x, .inl x', .inr y => hk.tri_left x x' y
    | .inl x, .inr y, .inl x' => hk.edist_left x x' y
    | .inl x, .inr y, .inr y' => hk.tri_right x y' y
    | .inr y, .inl x, .inl x' =>
        (hk.tri_left x' x y).trans_eq (by rw [edist_comm x' x, add_comm])
    | .inr y, .inl x, .inr y' => hk.edist_right x y y'
    | .inr y, .inr y', .inl x =>
        (hk.tri_right x y y').trans_eq (by rw [edist_comm y' y, add_comm])
    | .inr y, .inr y', .inr y'' => edist_triangle y y' y''

private lemma IsMetricCoupling.pseudoEMetricSpace_edist_inl_inl {X : Type u} {Y : Type v}
    [PseudoEMetricSpace X] [PseudoEMetricSpace Y] {k : X → Y → ℝ≥0∞}
    (hk : IsMetricCoupling k) (x x' : X) :
    hk.pseudoEMetricSpace.edist (.inl x) (.inl x') = edist x x' := rfl

private lemma IsMetricCoupling.pseudoEMetricSpace_edist_inl_inr {X : Type u} {Y : Type v}
    [PseudoEMetricSpace X] [PseudoEMetricSpace Y] {k : X → Y → ℝ≥0∞}
    (hk : IsMetricCoupling k) (x : X) (y : Y) :
    hk.pseudoEMetricSpace.edist (.inl x) (.inr y) = k x y := rfl

private lemma IsMetricCoupling.pseudoEMetricSpace_edist_inr_inl {X : Type u} {Y : Type v}
    [PseudoEMetricSpace X] [PseudoEMetricSpace Y] {k : X → Y → ℝ≥0∞}
    (hk : IsMetricCoupling k) (y : Y) (x : X) :
    hk.pseudoEMetricSpace.edist (.inr y) (.inl x) = k x y := rfl

private lemma IsMetricCoupling.pseudoEMetricSpace_edist_inr_inr {X : Type u} {Y : Type v}
    [PseudoEMetricSpace X] [PseudoEMetricSpace Y] {k : X → Y → ℝ≥0∞}
    (hk : IsMetricCoupling k) (y y' : Y) :
    hk.pseudoEMetricSpace.edist (.inr y) (.inr y') = edist y y' := rfl

private lemma isMetricCoupling_correspondence_shift {X : Type u} {Y : Type v}
    [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {R : Set (X × Y)} (d ε : ℝ≥0∞) (hd : eRelEDistortion R ≤ 2 * d) :
    IsMetricCoupling
      (fun x y ↦ ⨅ p ∈ R, edist x p.1 + (d + ε) + edist p.2 y) := by
  let k : X → Y → ℝ≥0∞ := fun x y ↦ ⨅ p ∈ R, edist x p.1 + (d + ε) + edist p.2 y
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x x' y
    change k x y ≤ edist x x' + k x' y
    simp only [k, ENNReal.add_iInf]
    refine iInf₂_mono fun p _ ↦ ?_
    have htri : edist x p.1 ≤ edist x x' + edist x' p.1 := edist_triangle x x' p.1
    calc edist x p.1 + (d + ε) + edist p.2 y
        ≤ (edist x x' + edist x' p.1) + (d + ε) + edist p.2 y := by gcongr
      _ = edist x x' + (edist x' p.1 + (d + ε) + edist p.2 y) := by ac_rfl
  · intro x y y'
    change k x y ≤ k x y' + edist y' y
    simp only [k, ENNReal.iInf_add]
    refine iInf₂_mono fun p _ ↦ ?_
    have htri : edist p.2 y ≤ edist p.2 y' + edist y' y := edist_triangle p.2 y' y
    calc edist x p.1 + (d + ε) + edist p.2 y
        ≤ edist x p.1 + (d + ε) + (edist p.2 y' + edist y' y) := by gcongr
      _ = edist x p.1 + (d + ε) + edist p.2 y' + edist y' y := by ac_rfl
  · intro x x' y
    change edist x x' ≤ k x y + k x' y
    simp only [k, ENNReal.iInf_add, ENNReal.add_iInf]
    exact le_iInf₂ fun q hq ↦ le_iInf₂ fun p hp ↦
      edist_le_shifted_sum (((le_max_left _ _).trans (le_eRelEDistortion hp hq)).trans hd)
  · intro x y y'
    change edist y y' ≤ k x y + k x y'
    simp only [k, ENNReal.iInf_add, ENNReal.add_iInf]
    refine le_iInf₂ fun q hq ↦ le_iInf₂ fun p hp ↦ ?_
    have hsum := edist_le_shifted_sum (x := y) (x' := y') (y := x) (ε := ε)
      (((le_max_right _ _).trans (le_eRelEDistortion hp hq)).trans hd)
    simpa only [edist_comm p.1 x, edist_comm q.1 x, edist_comm p.2 y, edist_comm q.2 y',
      add_comm, add_left_comm, add_assoc] using hsum

@[instance_reducible]
private noncomputable def sumEMetricSpaceOfPos {X : Type u} {Y : Type v}
    [EMetricSpace X] [EMetricSpace Y] {k : X → Y → ℝ≥0∞} (hk : IsMetricCoupling k)
    (hk_pos : ∀ x y, 0 < k x y) : EMetricSpace (X ⊕ Y) where
  toPseudoEMetricSpace := hk.pseudoEMetricSpace
  eq_of_edist_eq_zero := by
    rintro (x | y) (x' | y') h0
    · exact congrArg Sum.inl (eq_of_edist_eq_zero (hk.pseudoEMetricSpace_edist_inl_inl x x' ▸ h0))
    · exact absurd (hk.pseudoEMetricSpace_edist_inl_inr x y' ▸ h0) (hk_pos x y').ne'
    · exact absurd (hk.pseudoEMetricSpace_edist_inr_inl y x' ▸ h0) (hk_pos x' y).ne'
    · exact congrArg Sum.inr (eq_of_edist_eq_zero (hk.pseudoEMetricSpace_edist_inr_inr y y' ▸ h0))

private lemma iInf_hausdorffEDist_eq_top (X : Type u) (Y : Type v)
    [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (h : ∀ (Z : Type (max u v)) [EMetricSpace Z] (Φ : X → Z) (Ψ : Y → Z),
      hausdorffEDist (Set.range Φ) (Set.range Ψ) = ⊤) :
    (⨅ (Z : Type (max u v)) (_ : EMetricSpace Z) (Φ : X → Z) (Ψ : Y → Z)
      (_ : Isometry Φ) (_ : Isometry Ψ), hausdorffEDist (Set.range Φ) (Set.range Ψ)) = ⊤ :=
  iInf_eq_top.mpr fun Z ↦ iInf_eq_top.mpr fun _ ↦ iInf_eq_top.mpr fun Φ ↦
    iInf_eq_top.mpr fun Ψ ↦ iInf_eq_top.mpr fun _ ↦ iInf_eq_top.mpr fun _ ↦ h Z Φ Ψ

/-- Embedding characterization of `Papers.arxiv_2512_22776.eghDist`: on extended metric
spaces $X : \mathrm{Type}\ u$ and $Y : \mathrm{Type}\ v$, $d_{GH}(X, Y)$ equals the infimum of
Hausdorff edistances between isometric embeddings of $X$ and $Y$ into a common extended metric
space $Z : \mathrm{Type}\ (\max u\ v)$. -/
theorem eghDist_eq_iInf_isometry_hausdorffEDist (X : Type u) (Y : Type v)
    [EMetricSpace X] [EMetricSpace Y] :
    eghDist X Y =
      ⨅ (Z : Type (max u v)) (_ : EMetricSpace Z) (Φ : X → Z) (Ψ : Y → Z)
        (_ : Isometry Φ) (_ : Isometry Ψ), hausdorffEDist (Set.range Φ) (Set.range Ψ) := by
  let Rinf : ℝ≥0∞ :=
    ⨅ (Z : Type (max u v)) (_ : EMetricSpace Z) (Φ : X → Z) (Ψ : Y → Z)
      (_ : Isometry Φ) (_ : Isometry Ψ), hausdorffEDist (Set.range Φ) (Set.range Ψ)
  change eghDist X Y = Rinf
  rcases isEmpty_or_nonempty X with hX | hX' <;> rcases isEmpty_or_nonempty Y with hY | hY'
  · have h_egh : eghDist X Y = 0 := by
      rw [← nonpos_iff_eq_zero]
      let f : X → Y := fun x ↦ (hX.false x).elim
      let g : Y → X := fun y ↦ (hY.false y).elim
      refine (eghDist_le f g).trans ?_
      have hf0 : emetricDistortion f = 0 :=
        nonpos_iff_eq_zero.mp (emetricDistortion_le_iff.mpr fun x ↦ (hX.false x).elim)
      have hg0 : emetricDistortion g = 0 :=
        nonpos_iff_eq_zero.mp (emetricDistortion_le_iff.mpr fun y ↦ (hY.false y).elim)
      have hc0 : emetricCodistortion f g = 0 :=
        nonpos_iff_eq_zero.mp (emetricCodistortion_le_iff.mpr fun x ↦ (hX.false x).elim)
      simp [eghDistPair_def, hf0, hg0, hc0]
    have h_Rinf : Rinf = 0 := by
      rw [← nonpos_iff_eq_zero]
      let hk := isMetricCoupling_top (X := X) (Y := Y)
      let mZ := sumEMetricSpaceOfPos hk fun x _ ↦ (hX.false x).elim
      refine iInf_le_of_le (X ⊕ Y) (iInf_le_of_le mZ (iInf_le_of_le Sum.inl (iInf_le_of_le Sum.inr
        (iInf_le_of_le (@hk.pseudoEMetricSpace_edist_inl_inl)
          (iInf_le_of_le (@hk.pseudoEMetricSpace_edist_inr_inr) ?_)))))
      rw [Set.range_eq_empty Sum.inl, Set.range_eq_empty Sum.inr, hausdorffEDist_self]
    rw [h_egh, h_Rinf]
  · rw [(eghDist_eq_iInf X Y).trans (iInf_eq_top.mpr fun f ↦ iInf_eq_top.mpr fun g ↦
      (hX.false (g hY'.some)).elim)]
    exact (iInf_hausdorffEDist_eq_top X Y fun _ _ Φ Ψ ↦ by
      rw [Set.range_eq_empty Φ, hausdorffEDist_comm,
        hausdorffEDist_empty (Set.range_nonempty Ψ)]).symm
  · rw [(eghDist_eq_iInf X Y).trans (iInf_eq_top.mpr fun f ↦ iInf_eq_top.mpr fun g ↦
      (hY.false (f hX'.some)).elim)]
    exact (iInf_hausdorffEDist_eq_top X Y fun _ _ Φ Ψ ↦ by
      rw [Set.range_eq_empty Ψ, hausdorffEDist_empty (Set.range_nonempty Φ)]).symm
  · refine le_antisymm
      (le_iInf₂ fun Z _ ↦ le_iInf₂ fun Φ Ψ ↦ le_iInf₂ fun hΦ hΨ ↦
        ENNReal.le_of_forall_pos_le_add fun ε hε hfin ↦ emetricPair_le_of_hausdorffEDist_lt hΦ hΨ
          (ENNReal.lt_add_right hfin.ne (ENNReal.coe_pos.mpr hε).ne')) ?_
    rw [eghDist_eq_half_iInf_correspondence]
    simp_rw [ENNReal.iInf_div_of_ne two_ne_zero ENNReal.ofNat_ne_top]
    refine le_iInf fun R ↦ le_iInf fun hR ↦ ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    let d : ℝ≥0∞ := eRelEDistortion R / 2
    have h2d : eRelEDistortion R ≤ 2 * d := by
      dsimp only [d]; rw [mul_comm, ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
    let k : X → Y → ℝ≥0∞ := fun x y ↦ ⨅ p ∈ R, edist x p.1 + (d + ε) + edist p.2 y
    have hk := isMetricCoupling_correspondence_shift d (ε : ℝ≥0∞) h2d
    have hk_pos : ∀ x y, 0 < k x y := fun x y ↦ (ENNReal.coe_pos.mpr hε).trans_le
      (le_iInf₂ fun _ _ ↦ le_add_self.trans (le_add_self.trans le_self_add))
    let mZ := sumEMetricSpaceOfPos hk hk_pos
    let _ : EMetricSpace (X ⊕ Y) := mZ
    have hΦ : Isometry (Sum.inl : X → X ⊕ Y) := fun x x' ↦ hk.pseudoEMetricSpace_edist_inl_inl x x'
    have hΨ : Isometry (Sum.inr : Y → X ⊕ Y) := fun y y' ↦ hk.pseudoEMetricSpace_edist_inr_inr y y'
    calc
      Rinf ≤ hausdorffEDist (Set.range (Sum.inl : X → X ⊕ Y)) (Set.range Sum.inr) :=
        iInf_le_of_le (X ⊕ Y) (iInf_le_of_le mZ (iInf_le_of_le Sum.inl
          (iInf_le_of_le Sum.inr (iInf_le_of_le hΦ (iInf_le_of_le hΨ le_rfl)))))
      _ ≤ d + ε := by
        refine hausdorffEDist_le_of_mem_edist ?_ ?_
        · rintro _ ⟨x, rfl⟩
          obtain ⟨y, hxy⟩ := hR.exists_right x
          refine ⟨Sum.inr y, Set.mem_range_self y, ?_⟩
          change hk.pseudoEMetricSpace.edist (.inl x) (.inr y) ≤ d + ε
          rw [hk.pseudoEMetricSpace_edist_inl_inr]
          exact iInf₂_le_of_le (x, y) hxy (by simp)
        · rintro _ ⟨y, rfl⟩
          obtain ⟨x, hxy⟩ := hR.exists_left y
          refine ⟨Sum.inl x, Set.mem_range_self x, ?_⟩
          change hk.pseudoEMetricSpace.edist (.inr y) (.inl x) ≤ d + ε
          rw [hk.pseudoEMetricSpace_edist_inr_inl]
          exact iInf₂_le_of_le (x, y) hxy (by simp)

end Embeddings

/-- On pseudometric spaces, `Papers.arxiv_2512_22776.eghDist` coincides with
`Metric.correspondenceEGHDist`. -/
theorem eghDist_eq_correspondenceEGHDist (X Y : Type*)
    [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    eghDist X Y = correspondenceEGHDist X Y := by
  rw [eghDist_eq_half_iInf_correspondence, correspondenceEGHDist_def]
  exact congrArg (· / 2) (iInf_congr fun R ↦ iInf_congr fun _ ↦ eRelEDistortion_eq_edistortion R)

/-- On nonempty compact metric spaces $X$ and $Y$, `Papers.arxiv_2512_22776.eghDist X Y` coincides
with `ENNReal.ofReal (GromovHausdorff.ghDist X Y)`. -/
theorem eghDist_eq_ofReal_ghDist (X Y : Type*) [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    eghDist X Y = ENNReal.ofReal (ghDist X Y) := by
  rw [eghDist_eq_correspondenceEGHDist, correspondenceEGHDist_eq_ofReal_ghDist]

/-- Real Gromov–Hausdorff distance recovered as
`(Papers.arxiv_2512_22776.eghDist X Y).toReal`. -/
theorem ghDist_eq_toReal_eghDist (X Y : Type*) [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    ghDist X Y = (eghDist X Y).toReal := by
  rw [eghDist_eq_correspondenceEGHDist, ghDist_eq_toReal_correspondenceEGHDist]

end Characterizations

end Papers.arxiv_2512_22776
