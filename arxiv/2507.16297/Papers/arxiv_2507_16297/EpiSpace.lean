module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dietmar Ferger, "Epi-convergence in distribution of normal integrands with applications to sets
of epsilon-optimal solutions", arXiv:2507.16297 (v1), https://arxiv.org/abs/2507.16297. Original
paper copyright (c) 2025 Dietmar Ferger, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Topology.Hyperspace.Chabauty
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.MetricSpace.Polish
public import TauCeti.Topology.Semicontinuity.GammaConvergence

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# The Epi-Topology on Lower Semicontinuous Functions, Epigraphs, and Normal Integrands

This module formalizes Section 1 (and the geometric epigraph-rectangle identities of the Appendix)
of Dietmar Ferger, *"Epi-convergence in distribution of normal integrands with applications to sets
of epsilon-optimal solutions"* (`arXiv:2507.16297v1`), under standard Lean axioms:

1. **Lower semicontinuous extended-real function space $S(E)$**
   (`Papers.arxiv_2507_16297.EpiLSC`):
   bundled lower semicontinuous functions `E → EReal` with `FunLike`, extensionality, constant
   functions, `Inhabited`, and `Nontrivial` instances.
2. **Infimal functionals $I_A$** (`Papers.arxiv_2507_16297.EpiLSC.infOnSet`):
   $I_A(f) = \inf_{x \in A} f(x) \in [-\infty, +\infty]$, monotonicity, Galois/strict-bound
   identities, attainment of minimum on nonempty compact sets, and strict lower-bound equivalence
   on compact sets.
3. **Epi-topology $\tau_e$, Borel structure $\mathcal{B}_e$, and normal integrands**
   (`Papers.arxiv_2507_16297.EpiLSC.instTopologicalSpaceEpiLSC`,
   `Papers.arxiv_2507_16297.EpiLSC.epiTopology_le_iff`,
   `Papers.arxiv_2507_16297.IsNormalIntegrand`):
   $\tau_e$ defined directly as the coarsest topology on `EpiLSC E` making `infOnSet K` lower
   semicontinuous for every compact $K \subseteq E$ and `infOnSet G` upper semicontinuous for every
   open $G \subseteq E$, together with real-threshold open/closed sublevel and superlevel sets,
   the Borel $\sigma$-algebra $\mathcal{B}_e = \sigma(\tau_e)$, and measurable normal integrands
   `Z : Ω → EpiLSC E`.
4. **Epigraphs and Attouch's homeomorphism
   $\phi : (S(E), \tau_e) \xrightarrow{\sim} (\mathcal{E}, \sigma)$**
   (`Papers.arxiv_2507_16297.epigraph`,
   `Papers.arxiv_2507_16297.lowerSemicontinuous_iff_isClosed_epigraph`,
   `Papers.arxiv_2507_16297.EpiLSC.toChabautyEpigraph`,
   `Papers.arxiv_2507_16297.epigraphRange`,
   `Papers.arxiv_2507_16297.attouchHomeomorph`):
   closed-epigraph characterization of lower semicontinuity, open and compact rectangle hitting
   equivalences, closedness of $\mathcal{E} \subseteq \mathcal{F}(E \times \mathbb{R})$ in the
   Fell (`ChabautyCloseds`) topology over locally compact carrier spaces, Attouch's homeomorphism,
   and compactness, Hausdorff separation, second countability, metrizability, and Polish structure
   of `(EpiLSC E, τ_e)`.
5. **Sequential epi-convergence ($\Gamma$-convergence)**
   (`Papers.arxiv_2507_16297.EpiLSC.tendsto_atTop_iff_tendstoGamma`):
   over any first-countable carrier space $E$, convergence of a sequence in `(EpiLSC E, τ_e)` is
   equivalent to `TauCeti.TendstoGamma`, illustrated on `ℝ` by shifted quadratics.

## Main declarations

- `Papers.arxiv_2507_16297.EpiLSC`, `Papers.arxiv_2507_16297.EpiLSC.const`,
  `Papers.arxiv_2507_16297.EpiLSC.ofContinuousReal`: bundled lower semicontinuous functions
  `E → EReal`.
- `Papers.arxiv_2507_16297.EpiLSC.infOnSet`,
  `Papers.arxiv_2507_16297.EpiLSC.exists_eq_infOnSet_of_isCompact`,
  `Papers.arxiv_2507_16297.EpiLSC.lt_infOnSet_iff_of_isCompact`: the infimal functional $I_A$.
- `Papers.arxiv_2507_16297.EpiLSC.instTopologicalSpaceEpiLSC`,
  `Papers.arxiv_2507_16297.EpiLSC.lowerSemicontinuous_infOnSet_of_isCompact`,
  `Papers.arxiv_2507_16297.EpiLSC.upperSemicontinuous_infOnSet_of_isOpen`,
  `Papers.arxiv_2507_16297.EpiLSC.epiTopology_le_iff`,
  `Papers.arxiv_2507_16297.EpiLSC.isOpen_infOnSet_lt_of_isOpen`,
  `Papers.arxiv_2507_16297.EpiLSC.isOpen_gt_infOnSet_of_isCompact`,
  `Papers.arxiv_2507_16297.EpiLSC.isClosed_infOnSet_le_of_isCompact`,
  `Papers.arxiv_2507_16297.EpiLSC.isClosed_ge_infOnSet_of_isOpen`: the epi-topology $\tau_e$ and
  its universal and threshold properties.
- `Papers.arxiv_2507_16297.EpiLSC.instMeasurableSpaceEpiLSC`,
  `Papers.arxiv_2507_16297.EpiLSC.instBorelSpaceEpiLSC`,
  `Papers.arxiv_2507_16297.IsNormalIntegrand`: Borel measurability and normal integrands.
- `Papers.arxiv_2507_16297.epigraph`,
  `Papers.arxiv_2507_16297.lowerSemicontinuous_iff_isClosed_epigraph`,
  `Papers.arxiv_2507_16297.epigraph_inter_prod_Ioo_nonempty_iff`,
  `Papers.arxiv_2507_16297.epigraph_inter_prod_Icc_nonempty_iff`,
  `Papers.arxiv_2507_16297.EpiLSC.toChabautyEpigraph`,
  `Papers.arxiv_2507_16297.epigraphRange`,
  `Papers.arxiv_2507_16297.isClosed_epigraphRange`,
  `Papers.arxiv_2507_16297.EpiLSC.isClosedEmbedding_toChabautyEpigraph`,
  `Papers.arxiv_2507_16297.attouchHomeomorph`: epigraphs, rectangle hitting laws, and Attouch's
  homeomorphism.
- `Papers.arxiv_2507_16297.instCompactSpaceEpigraphRange`,
  `Papers.arxiv_2507_16297.EpiLSC.instCompactSpace`,
  `Papers.arxiv_2507_16297.EpiLSC.instT2Space`,
  `Papers.arxiv_2507_16297.EpiLSC.instSecondCountableTopology`,
  `Papers.arxiv_2507_16297.EpiLSC.instMetrizableSpace`,
  `Papers.arxiv_2507_16297.EpiLSC.instPolishSpace`: topological and Polish structure of
  `(EpiLSC E, τ_e)`.
- `Papers.arxiv_2507_16297.EpiLSC.tendsto_atTop_iff_tendstoGamma`,
  `Papers.arxiv_2507_16297.EpiLSC.shiftedQuadReal`, `Papers.arxiv_2507_16297.EpiLSC.quadReal`,
  `Papers.arxiv_2507_16297.EpiLSC.tendsto_shiftedQuadReal_atTop`: equivalence with sequential
  epi-convergence and concrete quadratic example on `ℝ`.

## Source correspondence

In `Epi_convergence_in_distribution.tex` (`arXiv:2507.16297v1`):
- Section 1, lines 173–177 ($S(E)$): `Papers.arxiv_2507_16297.EpiLSC`.
- Section 1, lines 179–182 ($I_A(f) = \inf_{x \in A} f(x)$):
  `Papers.arxiv_2507_16297.EpiLSC.infOnSet`,
  `Papers.arxiv_2507_16297.EpiLSC.exists_eq_infOnSet_of_isCompact`,
  `Papers.arxiv_2507_16297.EpiLSC.lt_infOnSet_iff_of_isCompact`.
- Section 1, lines 183–185 ($\tau_e$, sequential epi-convergence, $\mathcal{B}_e$, normal
  integrands) and Section 3, lines 377–393 (open/closed epigraph-subbasis threshold sets of
  Lemma 1):
  `Papers.arxiv_2507_16297.EpiLSC.instTopologicalSpaceEpiLSC`,
  `Papers.arxiv_2507_16297.EpiLSC.epiTopology_le_iff`,
  `Papers.arxiv_2507_16297.EpiLSC.isOpen_infOnSet_lt_of_isOpen`,
  `Papers.arxiv_2507_16297.EpiLSC.isOpen_gt_infOnSet_of_isCompact`,
  `Papers.arxiv_2507_16297.EpiLSC.isClosed_infOnSet_le_of_isCompact`,
  `Papers.arxiv_2507_16297.EpiLSC.isClosed_ge_infOnSet_of_isOpen`,
  `Papers.arxiv_2507_16297.EpiLSC.tendsto_atTop_iff_tendstoGamma`,
  `Papers.arxiv_2507_16297.EpiLSC.instMeasurableSpaceEpiLSC`,
  `Papers.arxiv_2507_16297.IsNormalIntegrand`.
- Section 1, lines 215–224 (epigraphs, closedness of $\mathrm{epi}(f)$, compactness of
  $(\mathcal{E}, \sigma)$, and Attouch's homeomorphism $\phi$) and Appendix lines 748–770
  (closed- and open-rectangle epigraph hitting equivalences):
  `Papers.arxiv_2507_16297.epigraph`,
  `Papers.arxiv_2507_16297.lowerSemicontinuous_iff_isClosed_epigraph`,
  `Papers.arxiv_2507_16297.epigraph_inter_prod_Icc_nonempty_iff`,
  `Papers.arxiv_2507_16297.epigraph_inter_prod_Ioo_nonempty_iff`,
  `Papers.arxiv_2507_16297.EpiLSC.toChabautyEpigraph`,
  `Papers.arxiv_2507_16297.epigraphRange`,
  `Papers.arxiv_2507_16297.isClosed_epigraphRange`,
  `Papers.arxiv_2507_16297.attouchHomeomorph`,
  `Papers.arxiv_2507_16297.instCompactSpaceEpigraphRange`,
  `Papers.arxiv_2507_16297.EpiLSC.instCompactSpace`,
  `Papers.arxiv_2507_16297.EpiLSC.instT2Space`,
  `Papers.arxiv_2507_16297.EpiLSC.instSecondCountableTopology`,
  `Papers.arxiv_2507_16297.EpiLSC.instMetrizableSpace`,
  `Papers.arxiv_2507_16297.EpiLSC.instPolishSpace`.
-/

public section

open Filter Function MeasureTheory Set Topology

namespace Papers.arxiv_2507_16297

open TopologicalSpace

/-! ### 1. Lower semicontinuous extended-real functions `EpiLSC E` -/

/-- The space $S(E)$ of all lower semicontinuous extended-real-valued functions `E → EReal` on a
topological space `E`. -/
structure EpiLSC (E : Type*) [TopologicalSpace E] where
  /-- The underlying extended-real-valued function `E → EReal`. -/
  toFun : E → EReal
  /-- Lower semicontinuity of `toFun` on `E`. -/
  lowerSemicontinuous' : LowerSemicontinuous toFun

namespace EpiLSC

attribute [nolint defsWithUnderscore] toFun

section Basic

variable {E : Type*} [TopologicalSpace E]

/-- `FunLike` coercion identifying each `f : EpiLSC E` with its underlying function `E → EReal`. -/
@[nolint defsWithUnderscore]
instance instFunLike : FunLike (EpiLSC E) E EReal where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext] theorem ext {f g : EpiLSC E} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

@[simp, grind =] theorem coe_mk (f : E → EReal) (hf : LowerSemicontinuous f) :
    ((⟨f, hf⟩ : EpiLSC E) : E → EReal) = f := rfl

@[simp, grind =] theorem mk_apply (f : E → EReal) (hf : LowerSemicontinuous f) (x : E) :
    (⟨f, hf⟩ : EpiLSC E) x = f x := rfl

@[simp, grind =] theorem toFun_eq_coe (f : EpiLSC E) : f.toFun = (f : E → EReal) := rfl

/-- Every `f : EpiLSC E` is lower semicontinuous on `E`. -/
theorem lowerSemicontinuous (f : EpiLSC E) : LowerSemicontinuous (f : E → EReal) :=
  f.lowerSemicontinuous'

/-- The constant lower semicontinuous function with value `c : EReal` on `E`. -/
@[expose, nolint defsWithUnderscore]
def const (c : EReal) : EpiLSC E := ⟨fun _ ↦ c, lowerSemicontinuous_const⟩

/-- Definitional unfolding of `EpiLSC.const`. -/
theorem const_def (c : EReal) : (const c : EpiLSC E) = ⟨fun _ ↦ c, lowerSemicontinuous_const⟩ :=
  rfl

@[simp, grind =] theorem coe_const (c : EReal) :
    ((const c : EpiLSC E) : E → EReal) = Function.const E c := rfl

@[simp, grind =] theorem const_apply (c : EReal) (x : E) : (const c : EpiLSC E) x = c := rfl

/-- Default element of `EpiLSC E`, given by the identically zero function `const 0`. -/
@[nolint defsWithUnderscore]
noncomputable instance instInhabited : Inhabited (EpiLSC E) := ⟨const 0⟩

/-- Whenever `E` is nonempty, `EpiLSC E` is nontrivial (`const ⊥ ≠ const ⊤`). -/
instance instNontrivial [Nonempty E] : Nontrivial (EpiLSC E) :=
  ⟨⟨const ⊥, const ⊤, fun h ↦ bot_ne_top (DFunLike.congr_fun h (Classical.arbitrary E))⟩⟩

/-- Bundling a continuous real-valued function `g : E → ℝ` as an element of `EpiLSC E`. -/
@[expose, nolint defsWithUnderscore]
def ofContinuousReal (g : E → ℝ) (hg : Continuous g) : EpiLSC E :=
  ⟨fun x ↦ (g x : EReal), (continuous_coe_real_ereal.comp hg).lowerSemicontinuous⟩

/-- Definitional unfolding of `EpiLSC.ofContinuousReal`. -/
theorem ofContinuousReal_def (g : E → ℝ) (hg : Continuous g) :
    ofContinuousReal g hg =
      ⟨fun x ↦ (g x : EReal), (continuous_coe_real_ereal.comp hg).lowerSemicontinuous⟩ := rfl

@[simp, grind =] theorem ofContinuousReal_apply (g : E → ℝ) (hg : Continuous g) (x : E) :
    ofContinuousReal g hg x = (g x : EReal) := rfl

/-! ### 2. The infimal functional `infOnSet` ($I_A$) -/

/-- The infimal functional $I_A(f) = \inf_{x \in A} f(x)$ of `f : EpiLSC E` over a subset
`A : Set E`, valued in the complete linear order `EReal` (so `infOnSet ∅ f = ⊤`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def infOnSet (A : Set E) (f : EpiLSC E) : EReal := ⨅ x ∈ A, f x

/-- Definitional unfolding of `EpiLSC.infOnSet`. -/
theorem infOnSet_def (A : Set E) (f : EpiLSC E) : infOnSet A f = ⨅ x ∈ A, f x := rfl

@[simp, grind =] theorem infOnSet_empty (f : EpiLSC E) : infOnSet (∅ : Set E) f = ⊤ := by
  simp [infOnSet_def]

@[simp, grind =] theorem infOnSet_singleton (x : E) (f : EpiLSC E) : infOnSet {x} f = f x := by
  simp [infOnSet_def]

@[simp, grind =] theorem infOnSet_univ (f : EpiLSC E) : infOnSet Set.univ f = ⨅ x, f x := by
  simp [infOnSet_def]

/-- Pointwise upper bound: `infOnSet A f ≤ f x` whenever `x ∈ A`. -/
theorem infOnSet_le_apply {A : Set E} {f : EpiLSC E} {x : E} (hx : x ∈ A) :
    infOnSet A f ≤ f x := iInf₂_le x hx

@[simp, grind =] theorem le_infOnSet_iff {A : Set E} {f : EpiLSC E} {c : EReal} :
    c ≤ infOnSet A f ↔ ∀ x ∈ A, c ≤ f x := le_iInf₂_iff

@[simp, grind =] theorem infOnSet_lt_iff {A : Set E} {f : EpiLSC E} {c : EReal} :
    infOnSet A f < c ↔ ∃ x ∈ A, f x < c := by simp [infOnSet_def, iInf_lt_iff]

/-- Antitonicity of `EpiLSC.infOnSet` with respect to set inclusion: `A ⊆ B → I_B(f) ≤ I_A(f)`. -/
theorem infOnSet_anti {A B : Set E} (hAB : A ⊆ B) (f : EpiLSC E) : infOnSet B f ≤ infOnSet A f :=
  biInf_mono hAB

/-- On any nonempty compact subset `K ⊆ E`, every `f : EpiLSC E` attains its infimum `infOnSet K f`
at some point `x ∈ K`. -/
theorem exists_eq_infOnSet_of_isCompact {K : Set E} (hK : IsCompact K) (hKne : K.Nonempty)
    (f : EpiLSC E) : ∃ x ∈ K, f x = infOnSet K f := by
  obtain ⟨x, hxK, hmin⟩ := (f.lowerSemicontinuous.lowerSemicontinuousOn K).exists_isMinOn hKne hK
  exact ⟨x, hxK, le_antisymm (le_iInf₂ fun y hyK ↦ hmin hyK) (infOnSet_le_apply hxK)⟩

/-- On a compact subset `K ⊆ E` (possibly empty), a finite threshold `(c : EReal)` lies strictly
below `infOnSet K f` if and only if `(c : EReal) < f x` for every `x ∈ K`. -/
theorem lt_infOnSet_iff_of_isCompact {K : Set E} (hK : IsCompact K) (f : EpiLSC E) (c : ℝ) :
    (c : EReal) < infOnSet K f ↔ ∀ x ∈ K, (c : EReal) < f x := by
  refine ⟨fun hc x hxK ↦ hc.trans_le (infOnSet_le_apply hxK), fun h ↦ ?_⟩
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp only [infOnSet_empty]
    exact EReal.coe_lt_top c
  · obtain ⟨x, hxK, hx_eq⟩ := exists_eq_infOnSet_of_isCompact hK hKne f
    exact hx_eq ▸ h x hxK

end Basic

/-! ### 3. The epi-topology $\tau_e$ and Borel structure on `EpiLSC E` -/

section EpiTopology

variable {E : Type*} [TopologicalSpace E]

/-- **The epi-topology $\tau_e$ on `EpiLSC E`**: the coarsest topology with respect to which
`infOnSet K` is lower semicontinuous for every compact `K ⊆ E` and `infOnSet G` is upper
semicontinuous for every open `G ⊆ E`. -/
@[nolint defsWithUnderscore]
instance instTopologicalSpaceEpiLSC : TopologicalSpace (EpiLSC E) :=
  (⨅ (K : Set E) (_ : IsCompact K),
    TopologicalSpace.generateFrom ((fun c : EReal ↦ {f : EpiLSC E | c < infOnSet K f}) '' univ)) ⊓
  (⨅ (G : Set E) (_ : IsOpen G),
    TopologicalSpace.generateFrom ((fun c : EReal ↦ {f : EpiLSC E | infOnSet G f < c}) '' univ))

/-- **Universal property of the epi-topology $\tau_e$**: a topology `t` on `EpiLSC E` is finer
than `instTopologicalSpaceEpiLSC` (`t ≤ instTopologicalSpaceEpiLSC`, i.e., every $\tau_e$-open set
is `t`-open) if and only if `infOnSet K` is `t`-lower semicontinuous for every compact `K ⊆ E` and
`infOnSet G` is `t`-upper semicontinuous for every open `G ⊆ E`. -/
theorem epiTopology_le_iff {t : TopologicalSpace (EpiLSC E)} :
    t ≤ instTopologicalSpaceEpiLSC ↔
      (∀ K : Set E, IsCompact K → @LowerSemicontinuous (EpiLSC E) EReal t _ (infOnSet K)) ∧
      (∀ G : Set E, IsOpen G → @UpperSemicontinuous (EpiLSC E) EReal t _ (infOnSet G)) := by
  change t ≤ _ ⊓ _ ↔ _
  rw [le_inf_iff]
  refine and_congr ?_ ?_
  · rw [le_iInf₂_iff]
    refine forall₂_congr fun K _ ↦ ?_
    rw [le_generateFrom_iff_subset_isOpen, @lowerSemicontinuous_iff_isOpen_preimage _ _ t]
    constructor
    · intro h c
      exact h ⟨c, mem_univ c, rfl⟩
    · rintro h _ ⟨c, -, rfl⟩
      exact h c
  · rw [le_iInf₂_iff]
    refine forall₂_congr fun G _ ↦ ?_
    rw [le_generateFrom_iff_subset_isOpen, @upperSemicontinuous_iff_isOpen_preimage _ _ t]
    constructor
    · intro h c
      exact h ⟨c, mem_univ c, rfl⟩
    · rintro h _ ⟨c, -, rfl⟩
      exact h c

variable (E) in
/-- Subbasis of open sets generating `instTopologicalSpaceEpiLSC`. -/
@[expose, nolint defsWithUnderscore]
def epiSubbasis : Set (Set (EpiLSC E)) :=
  {S | ∃ (K : Set E) (c : EReal), IsCompact K ∧ S = {f : EpiLSC E | c < infOnSet K f}} ∪
    {S | ∃ (G : Set E) (c : EReal), IsOpen G ∧ S = {f : EpiLSC E | infOnSet G f < c}}

variable (E) in
/-- Definitional unfolding of `EpiLSC.epiSubbasis`. -/
theorem epiSubbasis_def :
    epiSubbasis E =
      {S | ∃ (K : Set E) (c : EReal), IsCompact K ∧ S = {f : EpiLSC E | c < infOnSet K f}} ∪
        {S | ∃ (G : Set E) (c : EReal), IsOpen G ∧ S = {f : EpiLSC E | infOnSet G f < c}} :=
  rfl

/-- `instTopologicalSpaceEpiLSC` coincides with `generateFrom (epiSubbasis E)`. -/
theorem epiTopology_eq_generateFrom :
    (instTopologicalSpaceEpiLSC : TopologicalSpace (EpiLSC E)) =
      generateFrom (epiSubbasis E) := by
  refine le_antisymm ?_ ?_
  · rw [le_generateFrom_iff_subset_isOpen]
    rintro S (⟨K, c, hK, rfl⟩ | ⟨G, c, hG, rfl⟩)
    · exact ((epiTopology_le_iff.mp le_rfl).1 K hK).isOpen_preimage c
    · exact ((epiTopology_le_iff.mp le_rfl).2 G hG).isOpen_preimage c
  · rw [epiTopology_le_iff]
    refine ⟨fun K hK ↦ ?_, fun G hG ↦ ?_⟩
    · rw [@lowerSemicontinuous_iff_isOpen_preimage _ _ (generateFrom (epiSubbasis E))]
      intro c
      exact isOpen_generateFrom_of_mem (Or.inl ⟨K, c, hK, rfl⟩)
    · rw [@upperSemicontinuous_iff_isOpen_preimage _ _ (generateFrom (epiSubbasis E))]
      intro c
      exact isOpen_generateFrom_of_mem (Or.inr ⟨G, c, hG, rfl⟩)

/-- For every compact `K ⊆ E`, `infOnSet K : EpiLSC E → EReal` is lower semicontinuous with respect
to the epi-topology. -/
theorem lowerSemicontinuous_infOnSet_of_isCompact {K : Set E} (hK : IsCompact K) :
    LowerSemicontinuous (infOnSet K : EpiLSC E → EReal) :=
  (epiTopology_le_iff.mp le_rfl).1 K hK

/-- For every open `G ⊆ E`, `infOnSet G : EpiLSC E → EReal` is upper semicontinuous with respect to
the epi-topology. -/
theorem upperSemicontinuous_infOnSet_of_isOpen {G : Set E} (hG : IsOpen G) :
    UpperSemicontinuous (infOnSet G : EpiLSC E → EReal) :=
  (epiTopology_le_iff.mp le_rfl).2 G hG

/-- For open `G ⊆ E` and `a : ℝ`, `{f : EpiLSC E | infOnSet G f < a}` is open in the
epi-topology. -/
theorem isOpen_infOnSet_lt_of_isOpen {G : Set E} (hG : IsOpen G) (a : ℝ) :
    IsOpen {f : EpiLSC E | infOnSet G f < (a : EReal)} :=
  (upperSemicontinuous_infOnSet_of_isOpen hG).isOpen_preimage (a : EReal)

/-- For compact `K ⊆ E` and `a : ℝ`, `{f : EpiLSC E | a < infOnSet K f}` is open in the
epi-topology. -/
theorem isOpen_gt_infOnSet_of_isCompact {K : Set E} (hK : IsCompact K) (a : ℝ) :
    IsOpen {f : EpiLSC E | (a : EReal) < infOnSet K f} :=
  (lowerSemicontinuous_infOnSet_of_isCompact hK).isOpen_preimage (a : EReal)

/-- For compact `K ⊆ E` and `a : ℝ`, `{f : EpiLSC E | infOnSet K f ≤ a}` is closed in the
epi-topology. -/
theorem isClosed_infOnSet_le_of_isCompact {K : Set E} (hK : IsCompact K) (a : ℝ) :
    IsClosed {f : EpiLSC E | infOnSet K f ≤ (a : EReal)} :=
  (lowerSemicontinuous_infOnSet_of_isCompact hK).isClosed_preimage (a : EReal)

/-- For open `G ⊆ E` and `a : ℝ`, `{f : EpiLSC E | a ≤ infOnSet G f}` is closed in the
epi-topology. -/
theorem isClosed_ge_infOnSet_of_isOpen {G : Set E} (hG : IsOpen G) (a : ℝ) :
    IsClosed {f : EpiLSC E | (a : EReal) ≤ infOnSet G f} :=
  (upperSemicontinuous_infOnSet_of_isOpen hG).isClosed_preimage (a : EReal)

/-- The Borel $\sigma$-algebra $\mathcal{B}_e = \sigma(\tau_e)$ on `EpiLSC E` generated by the
epi-topology. -/
@[nolint defsWithUnderscore]
instance instMeasurableSpaceEpiLSC : MeasurableSpace (EpiLSC E) := borel (EpiLSC E)

/-- `EpiLSC E` is a `BorelSpace` with respect to `instMeasurableSpaceEpiLSC`. -/
instance instBorelSpaceEpiLSC : BorelSpace (EpiLSC E) := ⟨rfl⟩

end EpiTopology

end EpiLSC

/-! ### Normal integrands (`IsNormalIntegrand`) -/

section NormalIntegrand

variable {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]

/-- A mapping `Z : Ω → EpiLSC E` is a **normal integrand** on `Ω` if it is
$(\mathcal{A}, \mathcal{B}_e)$-measurable with respect to the Borel $\sigma$-algebra of the
epi-topology on `EpiLSC E`. -/
@[expose, nolint defsWithUnderscore]
def IsNormalIntegrand (Z : Ω → EpiLSC E) : Prop := Measurable Z

/-- Definitional unfolding of `IsNormalIntegrand`. -/
theorem isNormalIntegrand_def (Z : Ω → EpiLSC E) :
    IsNormalIntegrand Z = Measurable Z := rfl

@[simp, grind =] theorem isNormalIntegrand_iff {Z : Ω → EpiLSC E} :
    IsNormalIntegrand Z ↔ Measurable Z := Iff.rfl

/-- Every normal integrand `Z : Ω → EpiLSC E` is measurable. -/
theorem IsNormalIntegrand.measurable {Z : Ω → EpiLSC E}
    (hZ : IsNormalIntegrand Z) : Measurable Z := hZ

/-- Every constant map into `EpiLSC E` is a normal integrand. -/
theorem isNormalIntegrand_const (f : EpiLSC E) :
    IsNormalIntegrand (fun _ : Ω ↦ f) := measurable_const

/-- If `Z` is a normal integrand and `K ⊆ E` is compact, then `ω ↦ infOnSet K (Z ω)` is
measurable into `EReal`. -/
theorem IsNormalIntegrand.measurable_infOnSet_of_isCompact {Z : Ω → EpiLSC E}
    (hZ : IsNormalIntegrand Z) {K : Set E} (hK : IsCompact K) :
    Measurable (fun ω ↦ EpiLSC.infOnSet K (Z ω)) :=
  (EpiLSC.lowerSemicontinuous_infOnSet_of_isCompact hK).measurable.comp hZ

/-- If `Z` is a normal integrand and `G ⊆ E` is open, then `ω ↦ infOnSet G (Z ω)` is
measurable into `EReal`. -/
theorem IsNormalIntegrand.measurable_infOnSet_of_isOpen {Z : Ω → EpiLSC E}
    (hZ : IsNormalIntegrand Z) {G : Set E} (hG : IsOpen G) :
    Measurable (fun ω ↦ EpiLSC.infOnSet G (Z ω)) :=
  (EpiLSC.upperSemicontinuous_infOnSet_of_isOpen hG).measurable.comp hZ

end NormalIntegrand

/-! ### 4. Epigraphs, rectangle hitting laws, and Attouch's homeomorphism -/

section Epigraph

variable {E : Type*}

/-- The **epigraph** $\mathrm{epi}(f) = \{(x, r) \in E \times \mathbb{R} : f(x) \le r\}$ of an
extended-real-valued function `f : E → EReal`. -/
@[expose, nolint defsWithUnderscore]
def epigraph (f : E → EReal) : Set (E × ℝ) := {p : E × ℝ | f p.1 ≤ (p.2 : EReal)}

/-- Definitional unfolding of `TopologicalSpace.epigraph`. -/
theorem epigraph_def (f : E → EReal) : epigraph f = {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} := rfl

@[simp, grind =] theorem mem_epigraph_iff {f : E → EReal} {p : E × ℝ} :
    p ∈ epigraph f ↔ f p.1 ≤ (p.2 : EReal) := Iff.rfl

/-- Upward vertical closedness of `epigraph f`: if `(x, r) ∈ epigraph f` and `r ≤ s`, then
`(x, s) ∈ epigraph f`. -/
theorem epigraph_mono_right {f : E → EReal} {x : E} {r s : ℝ} (h : (x, r) ∈ epigraph f)
    (hrs : r ≤ s) : (x, s) ∈ epigraph f :=
  h.trans (EReal.coe_le_coe_iff.mpr hrs)

/-- Any function `f : E → EReal` is uniquely determined by its epigraph `epigraph f`. -/
theorem epigraph_injective : Injective (epigraph : (E → EReal) → Set (E × ℝ)) := by
  intro f g hfg
  funext x
  refine le_antisymm ?_ ?_
  · by_contra! hlt
    obtain ⟨r, hgr, hrf⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
    have hmem : (x, r) ∈ epigraph g := hgr.le
    rw [← hfg, mem_epigraph_iff] at hmem
    exact hrf.not_ge hmem
  · by_contra! hlt
    obtain ⟨r, hfr, hrg⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
    have hmem : (x, r) ∈ epigraph f := hfr.le
    rw [hfg, mem_epigraph_iff] at hmem
    exact hrg.not_ge hmem

end Epigraph

section ClosedEpigraph

variable {E : Type*} [TopologicalSpace E]

/-- **Closed-epigraph characterization of lower semicontinuity**: a function `f : E → EReal` is
lower semicontinuous on `E` if and only if its epigraph `epigraph f` is closed in `E × ℝ`. -/
theorem lowerSemicontinuous_iff_isClosed_epigraph {f : E → EReal} :
    LowerSemicontinuous f ↔ IsClosed (epigraph f) := by
  constructor
  · intro hf
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    rintro ⟨x, r⟩ hxr
    simp only [mem_compl_iff, mem_epigraph_iff, not_le] at hxr
    obtain ⟨q, hrq, hqfx⟩ := EReal.lt_iff_exists_real_btwn.mp hxr
    have hrq_real : r < q := EReal.coe_lt_coe_iff.mp hrq
    refine ⟨{y : E | (q : EReal) < f y} ×ˢ Iio q, ?_,
      (hf.isOpen_preimage (q : EReal)).prod isOpen_Iio, ⟨hqfx, hrq_real⟩⟩
    rintro ⟨y, t⟩ ⟨hqfy, htq⟩ hmem
    rw [mem_epigraph_iff] at hmem
    exact (EReal.coe_lt_coe_iff.mpr htq).not_ge (hqfy.le.trans hmem)
  · intro hcl
    rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro c
    have hreal : ∀ r : ℝ, IsOpen {y : E | (r : EReal) < f y} := fun r ↦ by
      have heq : {y : E | (r : EReal) < f y} = (fun y : E ↦ (y, r)) ⁻¹' (epigraph f)ᶜ := by
        ext y
        simp only [mem_preimage, mem_compl_iff, mem_epigraph_iff, not_le, mem_ofPred_eq]
      rw [heq]
      exact hcl.isOpen_compl.preimage (continuous_id.prodMk continuous_const)
    have hpre : f ⁻¹' Ioi c = ⋃ (r : ℝ) (_ : c < (r : EReal)), {y : E | (r : EReal) < f y} := by
      ext y
      simp only [mem_preimage, mem_Ioi, mem_iUnion, mem_ofPred_eq, exists_prop]
      exact ⟨fun hcy ↦ EReal.lt_iff_exists_real_btwn.mp hcy,
        fun ⟨r, hcr, hry⟩ ↦ hcr.trans hry⟩
    rw [hpre]
    exact isOpen_iUnion fun r ↦ isOpen_iUnion fun _ ↦ hreal r

/-- Mapping `f : EpiLSC E` to its closed epigraph inside the Chabauty–Fell hyperspace
`ChabautyCloseds (E × ℝ)`. -/
@[expose, nolint defsWithUnderscore]
def EpiLSC.toChabautyEpigraph (f : EpiLSC E) : ChabautyCloseds (E × ℝ) :=
  ⟨⟨epigraph f, lowerSemicontinuous_iff_isClosed_epigraph.mp f.lowerSemicontinuous⟩⟩

/-- Definitional unfolding of `EpiLSC.toChabautyEpigraph`. -/
theorem EpiLSC.toChabautyEpigraph_def (f : EpiLSC E) :
    f.toChabautyEpigraph =
      ⟨⟨epigraph f, lowerSemicontinuous_iff_isClosed_epigraph.mp f.lowerSemicontinuous⟩⟩ := rfl

@[simp, grind =] theorem EpiLSC.coe_toChabautyEpigraph (f : EpiLSC E) :
    (f.toChabautyEpigraph : Set (E × ℝ)) = epigraph f := rfl

@[simp, grind =] theorem EpiLSC.mem_toChabautyEpigraph_iff {f : EpiLSC E} {p : E × ℝ} :
    p ∈ f.toChabautyEpigraph ↔ f p.1 ≤ (p.2 : EReal) := Iff.rfl

/-- `EpiLSC.toChabautyEpigraph` is injective. -/
theorem EpiLSC.toChabautyEpigraph_injective :
    Injective (EpiLSC.toChabautyEpigraph : EpiLSC E → ChabautyCloseds (E × ℝ)) := fun _ _ hfg ↦
  DFunLike.coe_injective (epigraph_injective
    (congr_arg (SetLike.coe : ChabautyCloseds (E × ℝ) → Set (E × ℝ)) hfg))

variable (E) in
/-- The subspace $\mathcal{E} = \{\mathrm{epi}(f) : f \in S(E)\} \subseteq \mathcal{F}(E \times
\mathbb{R})$ of all closed epigraphs inside `ChabautyCloseds (E × ℝ)`. -/
@[expose, nolint defsWithUnderscore]
def epigraphRange : Set (ChabautyCloseds (E × ℝ)) :=
  range (EpiLSC.toChabautyEpigraph : EpiLSC E → ChabautyCloseds (E × ℝ))

variable (E) in
/-- Definitional unfolding of `TopologicalSpace.epigraphRange`. -/
theorem epigraphRange_def :
    epigraphRange E = range (EpiLSC.toChabautyEpigraph : EpiLSC E → ChabautyCloseds (E × ℝ)) := rfl

@[simp, grind =] theorem mem_epigraphRange_iff {F : ChabautyCloseds (E × ℝ)} :
    F ∈ epigraphRange E ↔ ∃ f : EpiLSC E, f.toChabautyEpigraph = F := Iff.rfl

/-- **Open rectangle hitting identity**: for any `G : Set E`, `f : EpiLSC E`, and `a < b` in `ℝ`,
`epigraph f` hits `G ×ˢ Set.Ioo a b` if and only if `infOnSet G f < (b : EReal)`. -/
theorem epigraph_inter_prod_Ioo_nonempty_iff {G : Set E} {f : EpiLSC E} {a b : ℝ} (hab : a < b) :
    (epigraph f ∩ (G ×ˢ Ioo a b)).Nonempty ↔ EpiLSC.infOnSet G f < (b : EReal) := by
  constructor
  · rintro ⟨⟨x, t⟩, hfx, hxG, -, htb⟩
    exact (EpiLSC.infOnSet_le_apply hxG).trans_lt
      (hfx.trans_lt (EReal.coe_lt_coe_iff.mpr htb))
  · intro hlt
    obtain ⟨x, hxG, hfx⟩ := EpiLSC.infOnSet_lt_iff.mp hlt
    have hmax : max (f x) (a : EReal) < (b : EReal) :=
      max_lt hfx (EReal.coe_lt_coe_iff.mpr hab)
    obtain ⟨t, hmax_lt, htb⟩ := EReal.lt_iff_exists_real_btwn.mp hmax
    have hfxt : f x ≤ (t : EReal) := (le_max_left _ _).trans hmax_lt.le
    have hat : a < t := EReal.coe_lt_coe_iff.mp ((le_max_right _ _).trans_lt hmax_lt)
    exact ⟨(x, t), hfxt, hxG, hat, EReal.coe_lt_coe_iff.mp htb⟩

/-- **Compact rectangle hitting identity**: for any compact `K : Set E`, `f : EpiLSC E`, and
`a ≤ b` in `ℝ`, `epigraph f` hits `K ×ˢ Set.Icc a b` if and only if `infOnSet K f ≤ (b : EReal)`. -/
theorem epigraph_inter_prod_Icc_nonempty_iff {K : Set E} (hK : IsCompact K) {f : EpiLSC E}
    {a b : ℝ} (hab : a ≤ b) :
    (epigraph f ∩ (K ×ˢ Icc a b)).Nonempty ↔ EpiLSC.infOnSet K f ≤ (b : EReal) := by
  constructor
  · rintro ⟨⟨x, t⟩, hfx, hxK, -, htb⟩
    exact (EpiLSC.infOnSet_le_apply hxK).trans (hfx.trans (EReal.coe_le_coe_iff.mpr htb))
  · intro hle
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp only [EpiLSC.infOnSet_empty] at hle
      exact absurd hle (EReal.coe_lt_top b).not_ge
    · obtain ⟨x, hxK, hx_eq⟩ := EpiLSC.exists_eq_infOnSet_of_isCompact hK hKne f
      have hfxb : f x ≤ (b : EReal) := hx_eq.trans_le hle
      exact ⟨(x, b), hfxb, hxK, hab, le_rfl⟩

/-- **Upward-closedness characterization of `epigraphRange E`**: a closed subset
`F : ChabautyCloseds (E × ℝ)` is the epigraph of some `f : EpiLSC E` if and only if `F` is
upward-closed in the real coordinate (`(x, r) ∈ F` and `r ≤ s` imply `(x, s) ∈ F`). -/
theorem mem_epigraphRange_iff_forall_le {F : ChabautyCloseds (E × ℝ)} :
    F ∈ epigraphRange E ↔ ∀ (x : E) (r s : ℝ), (x, r) ∈ F → r ≤ s → (x, s) ∈ F := by
  constructor
  · rintro ⟨f, rfl⟩ x r s hxr hrs
    exact epigraph_mono_right hxr hrs
  · intro hup
    let g : E → EReal := fun x ↦ ⨅ (t : ℝ) (_ : (x, t) ∈ F), (t : EReal)
    have hgep : epigraph g = (F : Set (E × ℝ)) := by
      ext ⟨x, r⟩
      simp only [mem_epigraph_iff, SetLike.mem_coe]
      refine ⟨fun hgr ↦ ?_, fun hxr ↦ iInf₂_le r hxr⟩
      have hseq : ∀ n : ℕ, (x, r + 1 / ((n : ℝ) + 1)) ∈ (F : Set (E × ℝ)) := fun n ↦ by
        let s : ℝ := r + 1 / ((n : ℝ) + 1)
        have hrs : r < s := lt_add_of_pos_right r (by positivity)
        have hgs : ⨅ (t : ℝ) (_ : (x, t) ∈ F), (t : EReal) < (s : EReal) :=
          hgr.trans_lt (EReal.coe_lt_coe_iff.mpr hrs)
        simp only [iInf_lt_iff, exists_prop] at hgs
        obtain ⟨t, htF, hts⟩ := hgs
        exact hup x t s htF (EReal.coe_lt_coe_iff.mp hts).le
      have htend : Tendsto (fun n : ℕ ↦ (x, r + 1 / ((n : ℝ) + 1))) atTop (𝓝 (x, r)) := by
        refine tendsto_const_nhds.prodMk_nhds ?_
        simpa only [add_zero] using
          (tendsto_const_nhds (x := r)).add tendsto_one_div_add_atTop_nhds_zero_nat
      exact F.isClosed.mem_of_tendsto htend (Eventually.of_forall hseq)
    have hg_lsc : LowerSemicontinuous g :=
      lowerSemicontinuous_iff_isClosed_epigraph.mpr (hgep ▸ F.isClosed)
    exact ⟨⟨g, hg_lsc⟩, SetLike.ext' hgep⟩

private lemma epiTopology_ge_induced_toChabautyEpigraph :
    TopologicalSpace.induced (EpiLSC.toChabautyEpigraph (E := E)) inferInstance ≤
      EpiLSC.instTopologicalSpaceEpiLSC := by
  rw [EpiLSC.epiTopology_le_iff]
  constructor
  · intro K hK
    rw [@lowerSemicontinuous_iff_isOpen_preimage _ _
      (TopologicalSpace.induced EpiLSC.toChabautyEpigraph inferInstance)]
    have hreal : ∀ a : ℝ,
        IsOpen[TopologicalSpace.induced EpiLSC.toChabautyEpigraph inferInstance]
          {f : EpiLSC E | (a : EReal) < EpiLSC.infOnSet K f} := fun a ↦ by
      have heq : {f : EpiLSC E | (a : EReal) < EpiLSC.infOnSet K f} =
          EpiLSC.toChabautyEpigraph ⁻¹'
            ChabautyCloseds.chabautyMiss (K ×ˢ Icc a a) := by
        ext f
        rw [mem_ofPred_eq, mem_preimage, ← ChabautyCloseds.compl_chabautyHit, mem_compl_iff,
          ChabautyCloseds.mem_chabautyHit, EpiLSC.coe_toChabautyEpigraph,
          epigraph_inter_prod_Icc_nonempty_iff hK le_rfl, not_le]
      rw [heq, isOpen_induced_iff]
      exact ⟨ChabautyCloseds.chabautyMiss (K ×ˢ Icc a a),
        ChabautyCloseds.isOpen_chabautyMiss (hK.prod isCompact_Icc), rfl⟩
    intro c
    cases c using EReal.rec with
    | top =>
      have hemp : EpiLSC.infOnSet K ⁻¹' Ioi (⊤ : EReal) = ∅ := by
        ext f; simp
      rw [hemp]
      exact @isOpen_empty _ (TopologicalSpace.induced EpiLSC.toChabautyEpigraph inferInstance)
    | coe a => exact hreal a
    | bot =>
      have hbot : EpiLSC.infOnSet K ⁻¹' Ioi (⊥ : EReal) =
          ⋃ n : ℕ, {f : EpiLSC E | ((-(n : ℝ) : ℝ) : EReal) < EpiLSC.infOnSet K f} := by
        ext f
        simp only [mem_preimage, mem_Ioi, mem_iUnion, mem_ofPred_eq]
        refine ⟨fun hb ↦ ?_, fun ⟨n, hn⟩ ↦ (EReal.bot_lt_coe _).trans hn⟩
        obtain ⟨r, -, hrf⟩ := EReal.lt_iff_exists_real_btwn.mp hb
        obtain ⟨n, hnr⟩ := exists_nat_gt (-r)
        have hlt : -(n : ℝ) < r := by linarith
        exact ⟨n, (EReal.coe_lt_coe_iff.mpr hlt).trans hrf⟩
      rw [hbot]
      exact @isOpen_iUnion _ _
        (TopologicalSpace.induced EpiLSC.toChabautyEpigraph inferInstance) _
        fun n ↦ hreal (-(n : ℝ))
  · intro G hG
    rw [@upperSemicontinuous_iff_isOpen_preimage _ _
      (TopologicalSpace.induced EpiLSC.toChabautyEpigraph inferInstance)]
    have hreal : ∀ b : ℝ,
        IsOpen[TopologicalSpace.induced EpiLSC.toChabautyEpigraph inferInstance]
          {f : EpiLSC E | EpiLSC.infOnSet G f < (b : EReal)} := fun b ↦ by
      have hb1 : b - 1 < b := sub_one_lt b
      have heq : {f : EpiLSC E | EpiLSC.infOnSet G f < (b : EReal)} =
          EpiLSC.toChabautyEpigraph ⁻¹'
            ChabautyCloseds.chabautyHit (G ×ˢ Ioo (b - 1) b) := by
        ext f
        simp only [mem_ofPred_eq, mem_preimage, ChabautyCloseds.mem_chabautyHit,
          EpiLSC.coe_toChabautyEpigraph]
        exact (epigraph_inter_prod_Ioo_nonempty_iff hb1).symm
      rw [heq, isOpen_induced_iff]
      exact ⟨ChabautyCloseds.chabautyHit (G ×ˢ Ioo (b - 1) b),
        ChabautyCloseds.isOpen_chabautyHit (hG.prod isOpen_Ioo), rfl⟩
    intro c
    cases c using EReal.rec with
    | bot =>
      have hemp : EpiLSC.infOnSet G ⁻¹' Iio (⊥ : EReal) = ∅ := by
        ext f; simp
      rw [hemp]
      exact @isOpen_empty _ (TopologicalSpace.induced EpiLSC.toChabautyEpigraph inferInstance)
    | coe b => exact hreal b
    | top =>
      have htop : EpiLSC.infOnSet G ⁻¹' Iio (⊤ : EReal) =
          ⋃ n : ℕ, {f : EpiLSC E | EpiLSC.infOnSet G f < ((n : ℝ) : EReal)} := by
        ext f
        simp only [mem_preimage, mem_Iio, mem_iUnion, mem_ofPred_eq]
        refine ⟨fun ht ↦ ?_, fun ⟨n, hn⟩ ↦ hn.trans (EReal.coe_lt_top _)⟩
        obtain ⟨r, hfr, -⟩ := EReal.lt_iff_exists_real_btwn.mp ht
        obtain ⟨n, hrn⟩ := exists_nat_gt r
        exact ⟨n, hfr.trans (EReal.coe_lt_coe_iff.mpr hrn)⟩
      rw [htop]
      exact @isOpen_iUnion _ _
        (TopologicalSpace.induced EpiLSC.toChabautyEpigraph inferInstance) _
        fun n ↦ hreal (n : ℝ)

/-- Over any locally compact space `E`, `EpiLSC.toChabautyEpigraph : EpiLSC E → ChabautyCloseds
(E × ℝ)` is continuous from the epi-topology into the Chabauty–Fell topology. -/
theorem EpiLSC.continuous_toChabautyEpigraph [LocallyCompactSpace E] :
    Continuous (EpiLSC.toChabautyEpigraph : EpiLSC E → ChabautyCloseds (E × ℝ)) := by
  rw [continuous_generateFrom_iff (b := ChabautyCloseds.chabautySubbasis (E × ℝ))]
  rintro S (⟨C, hC, rfl⟩ | ⟨W, hW, rfl⟩)
  · rw [isOpen_iff_forall_mem_open]
    intro f₀ hf₀
    rw [mem_preimage, ChabautyCloseds.mem_chabautyMiss, EpiLSC.coe_toChabautyEpigraph] at hf₀
    have hsep : ∀ p : C, ∃ (K : Set E) (q : ℝ),
        IsCompact K ∧ (p.1.1 ∈ interior K) ∧ p.1.2 < q ∧
          (q : EReal) < EpiLSC.infOnSet K f₀ := by
      rintro ⟨⟨x, r⟩, hxrC⟩
      have hnot : (x, r) ∉ epigraph f₀ := Disjoint.notMem_of_mem_right hf₀ hxrC
      rw [mem_epigraph_iff, not_le] at hnot
      obtain ⟨q, hrq, hqf₀⟩ := EReal.lt_iff_exists_real_btwn.mp hnot
      obtain ⟨K, hK, hxInt, hKsub⟩ :=
        exists_compact_subset (f₀.lowerSemicontinuous.isOpen_preimage (q : EReal)) hqf₀
      exact ⟨K, q, hK, hxInt, EReal.coe_lt_coe_iff.mp hrq,
        (EpiLSC.lt_infOnSet_iff_of_isCompact hK f₀ q).mpr hKsub⟩
    choose K q hK hxInt hrq hqInf using hsep
    obtain ⟨t, ht_cov⟩ := hC.elim_finite_subcover
      (fun p : C ↦ interior (K p) ×ˢ Iio (q p))
      (fun p ↦ isOpen_interior.prod isOpen_Iio)
      (fun z hzC ↦ mem_iUnion.mpr ⟨⟨z, hzC⟩, hxInt ⟨z, hzC⟩, hrq ⟨z, hzC⟩⟩)
    refine ⟨⋂ p ∈ (t : Set C), {f : EpiLSC E | (q p : EReal) < EpiLSC.infOnSet (K p) f},
      ?_, t.finite_toSet.isOpen_biInter fun p _ ↦
        EpiLSC.isOpen_gt_infOnSet_of_isCompact (hK p) (q p),
      mem_biInter fun p _ ↦ hqInf p⟩
    intro f hfU
    rw [mem_preimage, ChabautyCloseds.mem_chabautyMiss, EpiLSC.coe_toChabautyEpigraph,
      disjoint_right]
    rintro ⟨y, s⟩ hysC hysEpi
    obtain ⟨p, hpt, hyInt, hsq⟩ := mem_iUnion₂.mp (ht_cov hysC)
    have hqp : (q p : EReal) < EpiLSC.infOnSet (K p) f := mem_iInter₂.mp hfU p hpt
    have hle : (q p : EReal) < (s : EReal) :=
      (hqp.trans_le (EpiLSC.infOnSet_le_apply (interior_subset hyInt))).trans_le hysEpi
    exact hsq.not_ge (EReal.coe_lt_coe_iff.mp hle).le
  · rw [isOpen_iff_forall_mem_open]
    intro f₀ hf₀
    obtain ⟨⟨x, r⟩, hxrf₀, hxrW⟩ := hf₀
    have hnhds : W ∈ 𝓝 (x, r) := hW.mem_nhds hxrW
    rw [nhds_prod_eq, mem_prod_iff] at hnhds
    obtain ⟨U₁, hU₁, V₁, hV₁, hUV⟩ := hnhds
    obtain ⟨G, hGU₁, hGopen, hxG⟩ := _root_.mem_nhds_iff.mp hU₁
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV₁
    have hIoo : Ioo (r - ε) (r + ε) ⊆ V₁ := by
      intro t ht
      refine hball ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨{f : EpiLSC E | EpiLSC.infOnSet G f < ((r + ε : ℝ) : EReal)}, ?_,
      EpiLSC.isOpen_infOnSet_lt_of_isOpen hGopen (r + ε), ?_⟩
    · intro f hf
      have hhit : (epigraph f ∩ (G ×ˢ Ioo (r - ε) (r + ε))).Nonempty :=
        (epigraph_inter_prod_Ioo_nonempty_iff (by linarith : r - ε < r + ε)).mpr hf
      exact hhit.mono (inter_subset_inter_right _
        ((Set.prod_mono hGU₁ hIoo).trans hUV))
    · rw [mem_ofPred_eq]
      exact (EpiLSC.infOnSet_le_apply hxG).trans_lt
        (hxrf₀.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith)))

/-- Over a locally compact space `E`, `EpiLSC.toChabautyEpigraph` is a topological inducing map. -/
theorem EpiLSC.isInducing_toChabautyEpigraph [LocallyCompactSpace E] :
    IsInducing (EpiLSC.toChabautyEpigraph : EpiLSC E → ChabautyCloseds (E × ℝ)) :=
  ⟨le_antisymm EpiLSC.continuous_toChabautyEpigraph.le_induced
    epiTopology_ge_induced_toChabautyEpigraph⟩

/-- Over a locally compact space `E`, `EpiLSC.toChabautyEpigraph` is a topological embedding. -/
theorem EpiLSC.isEmbedding_toChabautyEpigraph [LocallyCompactSpace E] :
    IsEmbedding (EpiLSC.toChabautyEpigraph : EpiLSC E → ChabautyCloseds (E × ℝ)) :=
  ⟨EpiLSC.isInducing_toChabautyEpigraph, EpiLSC.toChabautyEpigraph_injective⟩

/-- Over a locally compact space `E`, the epigraph subspace `epigraphRange E` is closed in
`ChabautyCloseds (E × ℝ)`. -/
theorem isClosed_epigraphRange [LocallyCompactSpace E] :
    IsClosed (epigraphRange E) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro F hF
  rw [mem_compl_iff, mem_epigraphRange_iff_forall_le] at hF
  push Not at hF
  obtain ⟨x, r, s, hxrF, hrs, hxsF⟩ := hF
  have hr_lt_s : r < s := hrs.lt_of_ne fun heq ↦ hxsF (heq ▸ hxrF)
  have hopen_x : IsOpen {y : E | (y, s) ∈ (F : Set (E × ℝ))ᶜ} :=
    F.isClosed.isOpen_compl.preimage (continuous_id.prodMk continuous_const)
  obtain ⟨K, hK, hxInt, hKsub⟩ := exists_compact_subset hopen_x hxsF
  let W : Set (ChabautyCloseds (E × ℝ)) :=
    ChabautyCloseds.chabautyHit (interior K ×ˢ Ioo (r - 1) s) ∩
      ChabautyCloseds.chabautyMiss (K ×ˢ Icc s s)
  refine ⟨W, ?_,
    (ChabautyCloseds.isOpen_chabautyHit (isOpen_interior.prod isOpen_Ioo)).inter
      (ChabautyCloseds.isOpen_chabautyMiss (hK.prod isCompact_Icc)),
    ⟨⟨(x, r), hxrF, hxInt, sub_one_lt r, hr_lt_s⟩, ?_⟩⟩
  · rintro G ⟨⟨⟨y, t⟩, hytG, hyInt, -, hts⟩, hGmiss⟩ hGepi
    have hysG : (y, s) ∈ G :=
      mem_epigraphRange_iff_forall_le.mp hGepi y t s hytG hts.le
    exact Disjoint.notMem_of_mem_left hGmiss hysG ⟨interior_subset hyInt, le_rfl, le_rfl⟩
  · rw [ChabautyCloseds.mem_chabautyMiss, disjoint_right]
    rintro ⟨y, t⟩ ⟨hyK, hts1, hts2⟩ hytF
    have hts_eq : t = s := le_antisymm hts2 hts1
    exact hKsub hyK (hts_eq ▸ hytF)

/-- Over a locally compact space `E`, `EpiLSC.toChabautyEpigraph` is a closed topological
embedding into `ChabautyCloseds (E × ℝ)`. -/
theorem EpiLSC.isClosedEmbedding_toChabautyEpigraph [LocallyCompactSpace E] :
    IsClosedEmbedding (EpiLSC.toChabautyEpigraph : EpiLSC E → ChabautyCloseds (E × ℝ)) :=
  ⟨EpiLSC.isEmbedding_toChabautyEpigraph, isClosed_epigraphRange⟩

variable (E) in
/-- **Attouch's homeomorphism** $\phi : (S(E), \tau_e) \xrightarrow{\sim} (\mathcal{E}, \sigma)$
between `(EpiLSC E, τ_e)` and the closed subspace `epigraphRange E` of `ChabautyCloseds (E × ℝ)`
over a locally compact space `E`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def attouchHomeomorph [LocallyCompactSpace E] : EpiLSC E ≃ₜ epigraphRange E :=
  EpiLSC.isEmbedding_toChabautyEpigraph.toHomeomorph

@[simp, grind =] theorem coe_attouchHomeomorph_apply [LocallyCompactSpace E] (f : EpiLSC E) :
    (attouchHomeomorph E f : ChabautyCloseds (E × ℝ)) = f.toChabautyEpigraph := rfl

@[simp, grind =]
theorem attouchHomeomorph_symm_apply_toChabautyEpigraph [LocallyCompactSpace E] (f : EpiLSC E) :
    (attouchHomeomorph E).symm ⟨f.toChabautyEpigraph, ⟨f, rfl⟩⟩ = f :=
  (attouchHomeomorph E).symm_apply_apply f

/-- Over a locally compact space `E`, if `Z : Ω → EpiLSC E` is a normal integrand, then the
associated closed-epigraph random closed set `ω ↦ (Z ω).toChabautyEpigraph` is measurable with
respect to the Borel $\sigma$-algebra of `ChabautyCloseds (E × ℝ)`. -/
theorem IsNormalIntegrand.measurable_toChabautyEpigraph {Ω : Type*}
    [MeasurableSpace Ω] [LocallyCompactSpace E] [MeasurableSpace (ChabautyCloseds (E × ℝ))]
    [BorelSpace (ChabautyCloseds (E × ℝ))] {Z : Ω → EpiLSC E}
    (hZ : IsNormalIntegrand Z) :
    Measurable (fun ω ↦ (Z ω).toChabautyEpigraph) :=
  EpiLSC.continuous_toChabautyEpigraph.measurable.comp hZ

/-- Over a locally compact space `E`, the epigraph subspace `epigraphRange E` is compact. -/
instance instCompactSpaceEpigraphRange [LocallyCompactSpace E] :
    CompactSpace (epigraphRange E) :=
  isCompact_iff_compactSpace.mp isClosed_epigraphRange.isCompact

namespace EpiLSC

/-- Over a locally compact space `E`, `(EpiLSC E, τ_e)` is compact (`CompactSpace`). -/
instance instCompactSpace [LocallyCompactSpace E] : CompactSpace (EpiLSC E) :=
  (attouchHomeomorph E).symm.compactSpace

/-- Over a locally compact space `E`, `(EpiLSC E, τ_e)` is Hausdorff (`T2Space`). -/
instance instT2Space [LocallyCompactSpace E] : T2Space (EpiLSC E) :=
  isEmbedding_toChabautyEpigraph.t2Space

/-- Over a locally compact, Hausdorff, second-countable space `E`, `(EpiLSC E, τ_e)` is second
countable. -/
instance instSecondCountableTopology [LocallyCompactSpace E] [T2Space E]
    [SecondCountableTopology E] : SecondCountableTopology (EpiLSC E) :=
  isEmbedding_toChabautyEpigraph.secondCountableTopology

/-- Over a locally compact, Hausdorff, second-countable space `E`, `(EpiLSC E, τ_e)` is metrizable
(`MetrizableSpace`). -/
instance instMetrizableSpace [LocallyCompactSpace E] [T2Space E] [SecondCountableTopology E] :
    MetrizableSpace (EpiLSC E) :=
  isEmbedding_toChabautyEpigraph.metrizableSpace

/-- Over a locally compact, Hausdorff, second-countable space `E`, `(EpiLSC E, τ_e)` is a Polish
space (`PolishSpace`), being compact, Hausdorff, and second countable. -/
instance instPolishSpace [LocallyCompactSpace E] [T2Space E] [SecondCountableTopology E] :
    PolishSpace (EpiLSC E) := by
  let m : MetricSpace (EpiLSC E) := metrizableSpaceMetric (EpiLSC E)
  have hcomp : IsCompletelyMetrizableSpace (EpiLSC E) :=
    ⟨⟨m, rfl, inferInstance⟩⟩
  exact ⟨⟩

end EpiLSC

end ClosedEpigraph

/-! ### 5. Equivalence of $\tau_e$-convergence with sequential epi-convergence (`TendstoGamma`) -/

namespace EpiLSC

section GammaEquivalence

variable {E : Type*} [TopologicalSpace E]

/-- Over any topological space `E`, convergence `f n → g` in `(EpiLSC E, τ_e)` implies the
sequential $\Gamma$-liminf inequality `g x ≤ liminf (fun n ↦ f n (u n)) atTop` along every
convergent sequence `u n → x`. -/
theorem le_liminf_of_tendsto {f : ℕ → EpiLSC E} {g : EpiLSC E} (hf : Tendsto f atTop (𝓝 g))
    {x : E} {u : ℕ → E} (hu : Tendsto u atTop (𝓝 x)) :
    g x ≤ liminf (fun n ↦ f n (u n)) atTop := by
  refine le_of_forall_lt fun c hc ↦ ?_
  obtain ⟨r, hcr, hrg⟩ := EReal.lt_iff_exists_real_btwn.mp hc
  have hW : {y : E | (r : EReal) < g y} ∈ 𝓝 x :=
    (g.lowerSemicontinuous.isOpen_preimage (r : EReal)).mem_nhds hrg
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hu.eventually_mem hW)
  let K : Set E := insert x (range fun k : ℕ ↦ u (k + N))
  have hK : IsCompact K := (hu.comp (tendsto_add_atTop_nat N)).isCompact_insert_range
  have hrK : (r : EReal) < infOnSet K g := by
    rw [lt_infOnSet_iff_of_isCompact hK g r]
    rintro y (rfl | ⟨k, rfl⟩)
    · exact hrg
    · exact hN (k + N) (Nat.le_add_left N k)
  have hev_inf : ∀ᶠ n in atTop, (r : EReal) < infOnSet K (f n) :=
    hf.eventually ((isOpen_gt_infOnSet_of_isCompact hK r).mem_nhds hrK)
  have hev_le : ∀ᶠ n in atTop, (r : EReal) ≤ f n (u n) := by
    filter_upwards [hev_inf, eventually_ge_atTop N] with n hn hge
    have huK : u n ∈ K := Or.inr ⟨n - N, congr_arg u (Nat.sub_add_cancel hge)⟩
    exact hn.le.trans (infOnSet_le_apply huK)
  exact hcr.trans_le (le_liminf_of_le (by isBoundedDefault) hev_le)

/-- **Sequential convergence in the epi-topology equals epi-convergence ($\Gamma$-convergence)**:
over any first-countable topological space `E`, `Tendsto f atTop (𝓝 g)` in `(EpiLSC E, τ_e)` holds
if and only if `TauCeti.TendstoGamma (fun n x ↦ f n x) (fun x ↦ g x)`. -/
theorem tendsto_atTop_iff_tendstoGamma [FirstCountableTopology E] {f : ℕ → EpiLSC E}
    {g : EpiLSC E} :
    Tendsto f atTop (𝓝 g) ↔ TauCeti.TendstoGamma (fun n x ↦ f n x) (fun x ↦ g x) := by
  constructor
  · intro hf
    refine ⟨fun _ _ hu ↦ le_liminf_of_tendsto hf hu,
      TauCeti.gammaLimsup_le_iff.mp fun x ↦ ?_⟩
    rw [TauCeti.gammaLimsup_def]
    refine iSup₂_le fun s hs ↦ ?_
    by_contra! hlt
    obtain ⟨r, hgr, hrlim⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
    obtain ⟨G, hGs, hGopen, hxG⟩ := _root_.mem_nhds_iff.mp hs
    have hrG : infOnSet G g < (r : EReal) := (infOnSet_le_apply hxG).trans_lt hgr
    have hev : ∀ᶠ n in atTop, infOnSet G (f n) < (r : EReal) :=
      hf.eventually ((isOpen_infOnSet_lt_of_isOpen hGopen r).mem_nhds hrG)
    have hle : limsup (fun n ↦ ⨅ y ∈ s, f n y) atTop ≤ (r : EReal) := by
      refine limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [hev] with n hn
      exact (biInf_mono hGs).trans hn.le
    exact hrlim.not_ge hle
  · intro hγ
    rw [epiTopology_eq_generateFrom, tendsto_nhds_generateFrom_iff]
    rintro S (⟨K, c, hK, rfl⟩ | ⟨G, c, hG, rfl⟩) hgS
    · rcases K.eq_empty_or_nonempty with rfl | hKne
      · simp only [mem_ofPred_eq, infOnSet_empty] at hgS ⊢
        exact Eventually.of_forall fun _ ↦ hgS
      · rw [mem_ofPred_eq] at hgS
        obtain ⟨r, hcr, hrK⟩ := EReal.lt_iff_exists_real_btwn.mp hgS
        suffices hev : ∀ᶠ n in atTop, (r : EReal) ≤ infOnSet K (f n) from
          hev.mono fun _ hn ↦ hcr.trans_le hn
        by_contra hnot
        have hfreq : ∃ᶠ n in atTop, ∃ y ∈ K, f n y < (r : EReal) := by
          rw [Filter.not_eventually] at hnot
          refine hnot.mono fun n hn ↦ ?_
          rw [not_le, infOnSet_lt_iff] at hn
          exact hn
        obtain ⟨φ, hφ, hφP⟩ := extraction_of_frequently_atTop hfreq
        choose y hyK hyr using hφP
        obtain ⟨x₀, hx₀K, ψ, hψ, hyψ⟩ := hK.tendsto_subseq hyK
        have hg_le : g x₀ ≤ (r : EReal) := by
          calc g x₀ ≤ liminf (fun j ↦ f (φ (ψ j)) (y (ψ j))) atTop :=
                (hγ.comp (hφ.comp hψ).tendsto_atTop).le_liminf hyψ
            _ ≤ liminf (fun _ : ℕ ↦ (r : EReal)) atTop :=
                liminf_le_liminf (Eventually.of_forall fun j ↦ (hyr (ψ j)).le)
            _ = (r : EReal) := liminf_const (r : EReal)
        exact hrK.not_ge ((infOnSet_le_apply hx₀K).trans hg_le)
    · rw [mem_ofPred_eq] at hgS
      obtain ⟨x, hxG, hgx⟩ := infOnSet_lt_iff.mp hgS
      obtain ⟨u, hu, hlim⟩ := hγ.exists_tendsto_limsup_le x
      have hev_lt : ∀ᶠ n in atTop, f n (u n) < c :=
        eventually_lt_of_limsup_lt (hlim.trans_lt hgx)
      have hev_G : ∀ᶠ n in atTop, u n ∈ G := hu.eventually_mem (hG.mem_nhds hxG)
      filter_upwards [hev_G, hev_lt] with n hun hfn
      exact (infOnSet_le_apply hun).trans_lt hfn

end GammaEquivalence

/-! ### 6. Concrete non-degenerate quadratic example on `ℝ` -/

section RealWitness

/-- Shifted quadratic lower semicontinuous function $x \mapsto (x - \frac{1}{n+1})^2$ on `ℝ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def shiftedQuadReal (n : ℕ) : EpiLSC ℝ :=
  ofContinuousReal (fun x : ℝ ↦ (x - 1 / ((n : ℝ) + 1)) ^ 2) (by fun_prop)

/-- Unshifted quadratic lower semicontinuous function $x \mapsto x^2$ on `ℝ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def quadReal : EpiLSC ℝ :=
  ofContinuousReal (fun x : ℝ ↦ x ^ 2) (by fun_prop)

@[simp, grind =] theorem shiftedQuadReal_apply (n : ℕ) (x : ℝ) :
    shiftedQuadReal n x = (((x - 1 / ((n : ℝ) + 1)) ^ 2 : ℝ) : EReal) := rfl

@[simp, grind =] theorem quadReal_apply (x : ℝ) : quadReal x = ((x ^ 2 : ℝ) : EReal) := rfl

/-- `shiftedQuadReal 0 ≠ quadReal` on `ℝ` (witnessing a non-constant sequence in `EpiLSC ℝ`). -/
theorem shiftedQuadReal_zero_ne_quadReal : shiftedQuadReal 0 ≠ quadReal := by
  intro h
  have h0 := DFunLike.congr_fun h 0
  simp only [shiftedQuadReal_apply, quadReal_apply, Nat.cast_zero, zero_add, div_one, zero_sub,
    even_two.neg_pow, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    EReal.coe_eq_coe_iff] at h0
  norm_num at h0

/-- `shiftedQuadReal` $\Gamma$-converges to `quadReal` on `ℝ`. -/
theorem tendstoGamma_shiftedQuadReal :
    TauCeti.TendstoGamma (fun n x ↦ shiftedQuadReal n x) (fun x ↦ quadReal x) := by
  have hzero : TauCeti.TendstoGamma (fun _ : ℕ ↦ (fun _ : ℝ ↦ (0 : EReal)))
      (fun _ : ℝ ↦ (0 : EReal)) := lowerSemicontinuous_const.tendstoGamma_const
  have hadd := hzero.add_tendsto
    (g := fun (n : ℕ) (x : ℝ) ↦ (x - 1 / ((n : ℝ) + 1)) ^ 2) (g₀ := fun x : ℝ ↦ x ^ 2)
    (fun x u hu ↦ by
      have hsub : Tendsto (fun n : ℕ ↦ u n - 1 / ((n : ℝ) + 1)) atTop (𝓝 x) := by
        simpa only [sub_zero] using hu.sub tendsto_one_div_add_atTop_nhds_zero_nat
      exact hsub.pow 2)
  simp only [shiftedQuadReal_apply, quadReal_apply]
  simpa only [zero_add] using hadd

/-- `shiftedQuadReal` converges to `quadReal` in `(EpiLSC ℝ, τ_e)`. -/
theorem tendsto_shiftedQuadReal_atTop : Tendsto shiftedQuadReal atTop (𝓝 quadReal) :=
  tendsto_atTop_iff_tendstoGamma.mpr tendstoGamma_shiftedQuadReal

end RealWitness

end EpiLSC

end Papers.arxiv_2507_16297
