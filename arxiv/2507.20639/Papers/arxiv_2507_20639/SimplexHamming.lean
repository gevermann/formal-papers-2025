module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
  Matteo Bertuzzo, Alberto Ravagnani, Eitan Yaakobi,
  "The Coverage Depth Problem in DNA Storage Over Small Alphabets",
  arXiv:2507.20639 (v1), https://arxiv.org/abs/2507.20639.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2507.20639/README.md.
-/

public import PaperLib.InformationTheory.Coding.BinaryHamming
public import Papers.arxiv_2507_20639.Asymptotics
public import Papers.arxiv_2507_20639.CoverageDepth

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Coverage Depth of Simplex Codes and Hamming Codes

This module formalizes Section III (Theorem 3 and Example 1) and Section V (Theorem 4) of
Bertuzzo, Ravagnani, and Yaakobi, *The Coverage Depth Problem in DNA Storage Over Small Alphabets*
(`arXiv:2507.20639v1`):

1. **Projective evaluation and support-constrained subcodes of the simplex code**: for
   $\mathcal{S}(F, V) = \mathrm{im}(\mathrm{ev}_V) \subseteq F^{\mathbb{P}(V)}$, the subcode
   $\mathcal{S}(F, V)(S^{\mathsf{c}})$ is linearly isomorphic to the dual annihilator of
   $\mathrm{span}\{p.\mathrm{rep} : p \in S\}$, giving
   $\dim(\mathcal{S}(F, V)(S^{\mathsf{c}})) = \dim(V) - \dim(\mathrm{span}(S))$ and
   $\dim(\pi_S(\mathcal{S}(F, V))) = \dim(\mathrm{span}(S))$.
2. **Closed-form expected coverage depth of simplex codes (Section III, Theorem 3)**:
   $\mathbb{E}[\mathcal{S}(F, V)] = k + \sum_{i=1}^k (q^{i-1} - 1)/(q^k - q^{i-1})$.
3. **Zero-column replacement and optimality of the $[7, 3]_2$ binary simplex code
   (Section III, Example 1)**: replacing a zero column can only increase $\alpha(G, s)$ and
   decrease $\mathbb{E}[G]$; $\mathbb{E}[\mathcal{S}_3] = 47 / 12$, every $[7, 3]_2$ code not
   monomially equivalent to $\mathcal{S}_3$ has $\mathbb{E}[\mathcal{C}] \ge 17 / 4$, and
   $\mathbb{E}_{\mathrm{opt}}[7, 3]_2 = 47 / 12$.
4. **Closed-form expected coverage depth of Hamming codes (Section V, Theorem 4)**:
   via $\alpha(\mathcal{H}, s) = \beta_{s - (n - r)}(\mathcal{S}, n - s)$ and
   $\beta_{r - \ell}(\mathcal{S}(F, V), \ell) =
     \frac{1}{\ell!} \prod_{i=0}^{\ell-1} \frac{q^r - q^i}{q - 1}$,
   both $\mathcal{H}(F, V)$ and the binary Hamming code $\mathcal{H}_r$ satisfy Theorem 4.

## Main declarations

All declarations below live in `Papers.«arxiv-2507.20639»`:

* `card_projectivization_eq_projectiveLength`, `spanRep`,
  `dualAnnihilatorSpanRepEquivSupportedSubcodeCompl`, `finrank_supportedSubcode_simplexCode_compl`,
  `finrank_puncture_simplexCode`, `isCodeInformationSet_simplexCode_iff`.
* `expectedReadsCode_simplexCode`,
  `expectedReadsCode_eq_simplexExpectedReadsFormula_of_isMonomialEquivalent`,
  `expectedReadsCode_simplexCodeWith`, `expectedReadsMatrix_simplexCode`.
* `IsSpanningColSet.of_col_eq_zero_update`, `alphaMatrix_le_of_col_eq_zero`,
  `nonSpanningDrawCount_le_of_col_eq_zero`, `expectedReadsMatrix_le_of_col_eq_zero`,
  `expectedReadsCode_simplexCode_fin_three_zmod_two`,
  `seventeen_div_four_le_expectedReadsCode_of_alphaCode_le`,
  `seventeen_div_four_le_expectedReadsCode_of_not_isMonomialEquivalent_simplexCode`,
  `optimalExpectedReads_seven_three_zmod_two`.
* `betaCode_simplexCode_mul_factorial`, `betaCode_simplexCode_cast`,
  `expectedReadsCode_projectiveHammingCode`,
  `expectedReadsCode_eq_hammingExpectedReadsFormula_of_isMonomialEquivalent`,
  `expectedReadsCode_binaryHammingCode`.

## Source correspondence

* `final_version_isit.tex`:
  * `\label{thm_E_k_simplex}` (Section III, Theorem 3), Section III Example 1
    (`final_version_isit.tex:203-210`), and `\label{thm_E_k_Hamming}` (Section V, Theorem 4).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2507_20639

/-! ### Projective evaluation and support-constrained subcodes of `TauCeti.simplexCode` -/

section SimplexSubcodes

section
variable (F V : Type*) [Field F] [AddCommGroup V] [Module F V]

/-- The cardinality of the projective space $\mathbb{P}(V)$ over a finite field $F$ equals
`projectiveLength (Fintype.card F) (Module.finrank F V)`. -/
theorem card_projectivization_eq_projectiveLength [Fintype F]
    [Fintype (Projectivization F V)] :
    Fintype.card (Projectivization F V) =
      projectiveLength (Fintype.card F) (Module.finrank F V) := by
  rw [Fintype.card_eq_nat_card, Projectivization.card_of_finrank F V rfl,
    Nat.card_eq_fintype_card, projectiveLength_eq_sum Fintype.one_lt_card]

end

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- The subspace of $V$ spanned by the canonical line representatives `p.rep` of a finite subset
$S \subseteq \mathbb{P}(V)$. -/
noncomputable def spanRep (S : Finset (Projectivization F V)) : Submodule F V :=
  Submodule.span F (Projectivization.rep '' (S : Set (Projectivization F V)))

/-- Definitional expansion of `spanRep`. -/
theorem spanRep_def (S : Finset (Projectivization F V)) :
    spanRep S = Submodule.span F (Projectivization.rep '' (S : Set (Projectivization F V))) := by
  unfold spanRep; rfl

@[simp]
theorem spanRep_empty : spanRep (∅ : Finset (Projectivization F V)) = ⊥ := by
  simp [spanRep_def]

/-- Inserting a projective point `p` into `S` joins `spanRep S` with the line spanned by `p.rep`. -/
theorem spanRep_insert [DecidableEq (Projectivization F V)]
    (p : Projectivization F V) (S : Finset (Projectivization F V)) :
    spanRep (insert p S) = Submodule.span F {p.rep} ⊔ spanRep S := by
  rw [spanRep_def, spanRep_def, Finset.coe_insert, Set.image_insert_eq, Submodule.span_insert]

/-- Monotonicity of `spanRep` with respect to subset inclusion. -/
theorem spanRep_mono {S T : Finset (Projectivization F V)} (hST : S ⊆ T) :
    spanRep S ≤ spanRep T :=
  Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hST))

/-- The dimension of `spanRep S` is bounded above by the cardinality `S.card`. -/
theorem finrank_spanRep_le_card (S : Finset (Projectivization F V)) :
    Module.finrank F (spanRep S) ≤ S.card := by
  classical
  rw [spanRep_def, ← Finset.coe_image]
  refine (finrank_span_le_card _).trans ?_
  rw [Finset.toFinset_coe]
  exact Finset.card_image_le

section
variable (F V)

/-- A projective evaluation codeword `projectiveEvalLinearMap F V φ` belongs to the
support-constrained subcode `supportedSubcode (simplexCode F V) Sᶜ` if and only if `φ` lies in the
dual annihilator `(spanRep S).dualAnnihilator`. -/
theorem projectiveEvalLinearMap_mem_supportedSubcode_compl_iff
    [Fintype (Projectivization F V)] [DecidableEq (Projectivization F V)]
    (S : Finset (Projectivization F V)) (φ : Module.Dual F V) :
    TauCeti.projectiveEvalLinearMap F V φ ∈
        supportedSubcode (TauCeti.simplexCode F V) Sᶜ ↔
      φ ∈ (spanRep S).dualAnnihilator := by
  rw [mem_supportedSubcode_iff, Submodule.mem_dualAnnihilator]
  have hker : (∀ w ∈ spanRep S, φ w = 0) ↔
      Projectivization.rep '' (S : Set (Projectivization F V)) ⊆ LinearMap.ker φ := by
    rw [← Submodule.span_le, ← spanRep_def]; rfl
  rw [hker, Function.support_subset_iff]
  have hmem : TauCeti.projectiveEvalLinearMap F V φ ∈ TauCeti.simplexCode F V :=
    (TauCeti.mem_simplexCode F V).mpr ⟨φ, rfl⟩
  simp only [hmem, true_and, ne_eq, Finset.mem_compl, TauCeti.projectiveEvalLinearMap_apply,
    Set.subset_def, Set.mem_image, SetLike.mem_coe, LinearMap.mem_ker]
  refine ⟨?_, fun h p hne hp ↦ hne (h p.rep ⟨p, hp, rfl⟩)⟩
  rintro h _ ⟨p, hp, rfl⟩
  by_contra hne
  exact h p hne hp

/-- Canonical linear equivalence between the dual annihilator `(spanRep S).dualAnnihilator` and
the support-constrained subcode `supportedSubcode (TauCeti.simplexCode F V) Sᶜ`. -/
noncomputable def dualAnnihilatorSpanRepEquivSupportedSubcodeCompl
    [Fintype (Projectivization F V)] [DecidableEq (Projectivization F V)]
    (S : Finset (Projectivization F V)) :
    (spanRep S).dualAnnihilator ≃ₗ[F]
      supportedSubcode (TauCeti.simplexCode F V) Sᶜ :=
  LinearEquiv.ofBijective
    { toFun := fun φ ↦
        ⟨TauCeti.projectiveEvalLinearMap F V φ.1,
          (projectiveEvalLinearMap_mem_supportedSubcode_compl_iff F V S φ.1).mpr φ.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add (TauCeti.projectiveEvalLinearMap F V) _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul (TauCeti.projectiveEvalLinearMap F V) _ _) }
    ⟨fun φ ψ h ↦ Subtype.ext (TauCeti.projectiveEvalLinearMap_injective (congrArg Subtype.val h)),
      fun w ↦ by
        obtain ⟨φ, hφ⟩ := (TauCeti.mem_simplexCode F V).mp (mem_supportedSubcode_iff.mp w.2).1
        have hmem : φ ∈ (spanRep S).dualAnnihilator := by
          rw [← projectiveEvalLinearMap_mem_supportedSubcode_compl_iff F V S φ, hφ]; exact w.2
        exact ⟨⟨φ, hmem⟩, Subtype.ext hφ⟩⟩

/-- For any finite subset $S \subseteq \mathbb{P}(V)$,
$\dim(\mathcal{S}(F, V)(S^{\mathsf{c}})) = \dim(V) - \dim(\mathrm{span}(S))$. -/
theorem finrank_supportedSubcode_simplexCode_compl [FiniteDimensional F V]
    [Fintype (Projectivization F V)] [DecidableEq (Projectivization F V)]
    (S : Finset (Projectivization F V)) :
    Module.finrank F (supportedSubcode (TauCeti.simplexCode F V) Sᶜ) =
      Module.finrank F V - Module.finrank F (spanRep S) := by
  rw [← (dualAnnihilatorSpanRepEquivSupportedSubcodeCompl F V S).finrank_eq]
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq (spanRep S)
  omega

end

/-- For any finite subset $S \subseteq \mathbb{P}(V)$, the punctured simplex code
$\pi_S(\mathcal{S}(F, V))$ has dimension $\dim(\mathrm{span}(S))$. -/
theorem finrank_puncture_simplexCode [FiniteDimensional F V]
    [Finite (Projectivization F V)] (S : Finset (Projectivization F V)) :
    Module.finrank F
        (TauCeti.puncture (TauCeti.simplexCode F V) (S : Set (Projectivization F V))) =
      Module.finrank F (spanRep S) := by
  classical
  let _ : Fintype (Projectivization F V) := Fintype.ofFinite _
  have hrn := finrank_puncture_add_finrank_supportedSubcode_compl (TauCeti.simplexCode F V) S
  rw [TauCeti.finrank_simplexCode, finrank_supportedSubcode_simplexCode_compl F V] at hrn
  have hle : Module.finrank F (spanRep S) ≤ Module.finrank F V := Submodule.finrank_le (spanRep S)
  omega

/-- A coordinate subset $S \subseteq \mathbb{P}(V)$ is an information set for the projective
simplex code $\mathcal{S}(F, V)$ if and only if its representatives span $V$. -/
theorem isCodeInformationSet_simplexCode_iff [FiniteDimensional F V]
    [Finite (Projectivization F V)] (S : Finset (Projectivization F V)) :
    IsCodeInformationSet (TauCeti.simplexCode F V) S ↔ spanRep S = ⊤ := by
  rw [isCodeInformationSet_def, finrank_puncture_simplexCode, TauCeti.finrank_simplexCode]
  exact ⟨Submodule.eq_top_of_finrank_eq, fun h ↦ by rw [h, finrank_top]⟩

end SimplexSubcodes

/-! ### Section III, Theorem 3: Closed-form expected coverage depth of simplex codes -/

section SimplexCoverageDepth

private lemma summable_and_tsum_of_succ_eq_mul_add {a b : ℕ → ℝ} {r : ℝ}
    (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hrec : ∀ t, a (t + 1) = r * a t + b t) (hb_sum : Summable b) :
    Summable a ∧ (1 - r) * (∑' t, a t) = a 0 + ∑' t, b t := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hbound : ∀ n : ℕ, ∑ t ∈ Finset.range n, a t ≤ (a 0 + ∑' t, b t) / (1 - r) := fun n ↦ by
    have hle_succ : ∑ t ∈ Finset.range n, a t ≤ ∑ t ∈ Finset.range (n + 1), a t := by
      rw [Finset.sum_range_succ]; linarith [ha n]
    have hsum_succ : ∑ t ∈ Finset.range (n + 1), a t =
        a 0 + r * (∑ t ∈ Finset.range n, a t) + ∑ t ∈ Finset.range n, b t := by
      rw [Finset.sum_range_succ']
      simp_rw [hrec]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    have hb_le : ∑ t ∈ Finset.range n, b t ≤ ∑' t, b t :=
      hb_sum.sum_le_tsum (Finset.range n) (fun i _ ↦ hb i)
    exact hle_succ.trans ((le_div_iff₀' h1r).mpr (by nlinarith))
  have ha_sum : Summable a := summable_of_sum_range_le ha hbound
  refine ⟨ha_sum, ?_⟩
  have htsum := ha_sum.tsum_eq_zero_add
  simp_rw [hrec] at htsum
  rw [Summable.tsum_add (ha_sum.mul_left r) hb_sum, tsum_mul_left] at htsum
  linarith

private def finSuccEquiv (α : Type*) (t : ℕ) :
    (Fin (t + 1) → α) ≃ α × (Fin t → α) where
  toFun ω := (ω (Fin.last t), ω ∘ Fin.castSucc)
  invFun p := Fin.snoc p.2 p.1
  left_inv ω := by
    ext i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl <;> simp
  right_inv p := Prod.ext (by simp) (funext fun _ ↦ by simp)

private lemma image_univ_finSuccEquiv {α : Type*} [DecidableEq α] {t : ℕ}
    (ω : Fin (t + 1) → α) :
    (Finset.univ : Finset (Fin (t + 1))).image ω =
      insert (finSuccEquiv α t ω).1
        ((Finset.univ : Finset (Fin t)).image (finSuccEquiv α t ω).2) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, finSuccEquiv,
    Equiv.coe_fn_mk, Function.comp_apply]
  constructor
  · rintro ⟨i, rfl⟩
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · exact Or.inr ⟨j, rfl⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨j, rfl⟩)
    · exact ⟨Fin.last t, rfl⟩
    · exact ⟨j.castSucc, rfl⟩

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

private noncomputable def inSubspaceFinset [Fintype (Projectivization F V)]
    (W : Submodule F V) : Finset (Projectivization F V) := by
  classical exact Finset.univ.filter (fun p : Projectivization F V ↦ p.rep ∈ W)

private lemma mem_inSubspaceFinset_iff [Fintype (Projectivization F V)]
    {W : Submodule F V} {p : Projectivization F V} :
    p ∈ inSubspaceFinset W ↔ p.rep ∈ W := by
  unfold inSubspaceFinset; simp

private lemma card_inSubspaceFinset [Fintype F]
    [Fintype (Projectivization F V)] (W : Submodule F V) :
    (inSubspaceFinset W).card =
      projectiveLength (Fintype.card F) (Module.finrank F W) := by
  classical
  let ιW := Projectivization.map W.subtype W.subtype_injective
  have hιW_inj : Function.Injective ιW :=
    Projectivization.map_injective W.subtype W.subtype_injective
  have : Finite (Projectivization F W) := Finite.of_injective ιW hιW_inj
  let _ : Fintype (Projectivization F W) := Fintype.ofFinite _
  have himg : Finset.univ.image ιW = inSubspaceFinset W := by
    ext p
    simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_inSubspaceFinset_iff]
    constructor
    · rintro ⟨q, rfl⟩
      induction q using Projectivization.ind with | h w hw =>
      dsimp only [ιW]
      rw [Projectivization.map_mk]
      obtain ⟨a, ha⟩ :=
        Projectivization.exists_smul_eq_mk_rep F (W.subtype w) (by simpa using hw)
      have hrep :
          (Projectivization.mk F (W.subtype w) (by simpa using hw)).rep = (a : F) • w.1 := by
        simpa [Units.smul_def] using ha.symm
      rw [hrep]
      exact W.smul_mem (a : F) w.2
    · intro hp
      exact ⟨Projectivization.mk F ⟨p.rep, hp⟩ (by simpa [Subtype.ext_iff] using p.rep_ne_zero),
        by simp [ιW, Projectivization.map_mk]⟩
  rw [← himg, Finset.card_image_of_injective _ hιW_inj, Finset.card_univ,
    card_projectivization_eq_projectiveLength F W]

private lemma sup_span_rep_eq_self {W : Submodule F V} {p : Projectivization F V}
    (hp : p.rep ∈ W) :
    W ⊔ Submodule.span F {p.rep} = W :=
  sup_eq_left.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hp))

private lemma finrank_sup_span_rep_of_notMem [FiniteDimensional F V]
    {W : Submodule F V} {p : Projectivization F V} (hp : p.rep ∉ W) :
    Module.finrank F ↥(W ⊔ Submodule.span F {p.rep}) = Module.finrank F W + 1 := by
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span F {p.rep})
  have hinf : W ⊓ Submodule.span F {p.rep} = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    rcases Submodule.mem_inf.mp hx with ⟨hxW, hxp⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxp
    by_cases hc : c = 0
    · simp [hc]
    · exfalso
      have hmem : c⁻¹ • (c • p.rep) ∈ W := W.smul_mem c⁻¹ hxW
      rw [inv_smul_smul₀ hc] at hmem
      exact hp hmem
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton p.rep_ne_zero] at hsum
  exact hsum

private noncomputable def nonSpanningFromCount [Fintype (Projectivization F V)]
    (W : Submodule F V) (t : ℕ) : ℕ := by
  classical
  exact (((Finset.univ : Finset (Fin t → Projectivization F V)).filter
    (fun ω ↦ W ⊔ spanRep (Finset.univ.image ω) ≠ ⊤))).card

private lemma nonSpanningFromCount_def [Fintype (Projectivization F V)]
    [DecidableEq (Projectivization F V)] (W : Submodule F V) (t : ℕ)
    [DecidablePred (fun ω : Fin t → Projectivization F V ↦
      W ⊔ spanRep (Finset.univ.image ω) ≠ ⊤)] :
    nonSpanningFromCount W t =
      (((Finset.univ : Finset (Fin t → Projectivization F V)).filter
        (fun ω ↦ W ⊔ spanRep (Finset.univ.image ω) ≠ ⊤))).card := by
  unfold nonSpanningFromCount; congr!

private lemma nonSpanningFromCount_bot [FiniteDimensional F V]
    [Fintype (Projectivization F V)] (t : ℕ) :
    nonSpanningFromCount (⊥ : Submodule F V) t =
      nonInfoDrawCount (TauCeti.simplexCode F V) t := by
  classical
  rw [nonSpanningFromCount_def, nonInfoDrawCount_def]
  refine congrArg Finset.card (Finset.filter_congr fun ω _ ↦ ?_)
  rw [bot_sup_eq, ne_eq, isCodeInformationSet_simplexCode_iff]

private lemma nonSpanningFromCount_top [Fintype (Projectivization F V)] (t : ℕ) :
    nonSpanningFromCount (⊤ : Submodule F V) t = 0 := by
  classical
  rw [nonSpanningFromCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro ω _; simp

private lemma nonSpanningFromCount_zero_of_ne_top [Fintype (Projectivization F V)]
    {W : Submodule F V} (hW : W ≠ ⊤) :
    nonSpanningFromCount W 0 = 1 := by
  classical
  rw [nonSpanningFromCount_def]
  have hflt : ((Finset.univ : Finset (Fin 0 → Projectivization F V)).filter
      (fun ω ↦ W ⊔ spanRep (Finset.univ.image ω) ≠ ⊤)) = Finset.univ := by
    ext ω; simp [hW]
  rw [hflt, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]

private lemma nonSpanningFromCount_succ [Fintype (Projectivization F V)]
    (W : Submodule F V) (t : ℕ) :
    nonSpanningFromCount W (t + 1) =
      ∑ p : Projectivization F V,
        nonSpanningFromCount (W ⊔ Submodule.span F {p.rep}) t := by
  classical
  rw [nonSpanningFromCount_def]
  let e := finSuccEquiv (Projectivization F V) t
  have hcard_prod :
      (((Finset.univ : Finset (Fin (t + 1) → Projectivization F V)).filter
        (fun ω ↦ W ⊔ spanRep (Finset.univ.image ω) ≠ ⊤))).card =
      (((Finset.univ : Finset (Projectivization F V × (Fin t → Projectivization F V))).filter
        (fun q ↦ (W ⊔ Submodule.span F {q.1.rep}) ⊔
          spanRep (Finset.univ.image q.2) ≠ ⊤))).card := by
    refine Finset.card_bij (fun ω _ ↦ e ω) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
    · intro ω hω
      rw [Finset.mem_filter] at hω ⊢
      have hsup : W ⊔ spanRep (Finset.univ.image ω) =
          (W ⊔ Submodule.span F {(e ω).1.rep}) ⊔ spanRep (Finset.univ.image (e ω).2) := by
        rw [image_univ_finSuccEquiv ω, spanRep_insert, sup_assoc]
      exact ⟨Finset.mem_univ _, hsup ▸ hω.2⟩
    · intro q hq
      rw [Finset.mem_filter] at hq
      refine ⟨e.symm q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply q⟩
      rw [image_univ_finSuccEquiv (e.symm q), e.apply_symm_apply, spanRep_insert, ← sup_assoc]
      exact hq.2
  rw [hcard_prod, ← Finset.univ_product_univ, Finset.card_eq_sum_ones, Finset.sum_filter,
    Finset.sum_product]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  dsimp only
  rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones, ← nonSpanningFromCount_def]

private lemma summable_and_tsum_nonSpanningFromCount [Fintype F] [FiniteDimensional F V]
    [Fintype (Projectivization F V)] :
    ∀ (d : ℕ) (W : Submodule F V),
      Module.finrank F V - Module.finrank F W = d →
      Summable (fun t : ℕ ↦
        (nonSpanningFromCount W t : ℝ) / (Fintype.card (Projectivization F V) : ℝ) ^ t) ∧
      (∑' t : ℕ,
        (nonSpanningFromCount W t : ℝ) / (Fintype.card (Projectivization F V) : ℝ) ^ t) =
        ∑ j ∈ Finset.Ico (Module.finrank F W) (Module.finrank F V),
          (1 + ((Fintype.card F : ℝ) ^ j - 1) /
            ((Fintype.card F : ℝ) ^ (Module.finrank F V) - (Fintype.card F : ℝ) ^ j))
  | 0, W, hd => by
      have hle : Module.finrank F W ≤ Module.finrank F V := Submodule.finrank_le W
      have heq : Module.finrank F W = Module.finrank F V := by omega
      have htop : W = ⊤ := Submodule.eq_top_of_finrank_eq heq
      subst htop; simp [nonSpanningFromCount_top, heq]
  | d + 1, W, hd => by
      classical
      let q := Fintype.card F
      let k := Module.finrank F V
      let i := Module.finrank F W
      let N := Fintype.card (Projectivization F V)
      have hq : 2 ≤ q := Fintype.one_lt_card
      have hik : i < k := by omega
      have hW_ne_top : W ≠ ⊤ := fun htop ↦ by
        have hik_eq : i = k := by dsimp only [i, k]; rw [htop, finrank_top]
        omega
      have hN_eq : N = projectiveLength q k := card_projectivization_eq_projectiveLength F V
      have hMi_eq : (inSubspaceFinset W).card = projectiveLength q i := card_inSubspaceFinset W
      have hMi_lt_N : (inSubspaceFinset W).card < N := by
        rw [hMi_eq, hN_eq, projectiveLength_eq_sum hq i, projectiveLength_eq_sum hq k,
          ← Finset.sum_range_add_sum_Ico _ hik.le]
        have hpos : 0 < ∑ j ∈ Finset.Ico i k, q ^ j :=
          Finset.sum_pos (fun j _ ↦ Nat.pos_of_ne_zero (pow_ne_zero j (by omega)))
            (Finset.nonempty_Ico.mpr hik)
        omega
      have hN_pos : (0 : ℝ) < (N : ℝ) :=
        Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) hMi_lt_N)
      let S_next : ℝ :=
        ∑ j ∈ Finset.Ico (i + 1) k, (1 + ((q : ℝ) ^ j - 1) / ((q : ℝ) ^ k - (q : ℝ) ^ j))
      have h_ih : ∀ p ∈ (inSubspaceFinset W)ᶜ,
          Summable (fun t : ℕ ↦
            (nonSpanningFromCount (W ⊔ Submodule.span F {p.rep}) t : ℝ) / (N : ℝ) ^ t) ∧
          (∑' t : ℕ,
            (nonSpanningFromCount (W ⊔ Submodule.span F {p.rep}) t : ℝ) / (N : ℝ) ^ t) =
            S_next := fun p hp ↦ by
        have hpW : p.rep ∉ W := by simpa [mem_inSubspaceFinset_iff] using Finset.mem_compl.mp hp
        have hdim' : Module.finrank F ↥(W ⊔ Submodule.span F {p.rep}) = i + 1 :=
          finrank_sup_span_rep_of_notMem hpW
        have hres := summable_and_tsum_nonSpanningFromCount d
          (W ⊔ Submodule.span F {p.rep}) (by omega)
        rwa [hdim'] at hres
      let a : ℕ → ℝ := fun t ↦ (nonSpanningFromCount W t : ℝ) / (N : ℝ) ^ t
      let r : ℝ := ((inSubspaceFinset W).card : ℝ) / (N : ℝ)
      let b : ℕ → ℝ := fun t ↦ (1 / (N : ℝ)) * ∑ p ∈ (inSubspaceFinset W)ᶜ,
        (nonSpanningFromCount (W ⊔ Submodule.span F {p.rep}) t : ℝ) / (N : ℝ) ^ t
      have hrec : ∀ t : ℕ, a (t + 1) = r * a t + b t := fun t ↦ by
        dsimp only [a, r, b]
        rw [nonSpanningFromCount_succ, ← Finset.sum_add_sum_compl (inSubspaceFinset W)]
        have h_in : (∑ p ∈ inSubspaceFinset W,
            nonSpanningFromCount (W ⊔ Submodule.span F {p.rep}) t) =
            (inSubspaceFinset W).card * nonSpanningFromCount W t := by
          rw [Finset.sum_congr rfl fun p hp ↦ by
            rw [sup_span_rep_eq_self (mem_inSubspaceFinset_iff.mp hp)],
            Finset.sum_const, smul_eq_mul]
        rw [h_in, pow_succ']; push_cast; simp_rw [div_eq_mul_inv, ← Finset.sum_mul]; ring
      have hr0 : 0 ≤ r := by positivity
      have hr1 : r < 1 := (div_lt_one hN_pos).mpr (Nat.cast_lt.mpr hMi_lt_N)
      have hb_sum : Summable b :=
        (summable_sum fun p hp ↦ (h_ih p hp).1).mul_left (1 / (N : ℝ))
      obtain ⟨ha_sum, hlin⟩ := summable_and_tsum_of_succ_eq_mul_add
        (fun _ ↦ by positivity) (fun _ ↦ by positivity) hr0 hr1 hrec hb_sum
      have ha0 : a 0 = 1 := by simp [a, nonSpanningFromCount_zero_of_ne_top hW_ne_top]
      have hb_tsum : (∑' t, b t) = (1 - r) * S_next := by
        dsimp only [b]
        rw [tsum_mul_left, Summable.tsum_finsetSum (fun p hp ↦ (h_ih p hp).1),
          Finset.sum_congr rfl (fun p hp ↦ (h_ih p hp).2), Finset.sum_const, nsmul_eq_mul,
          Finset.card_compl, Nat.cast_sub (Finset.card_le_univ _)]
        dsimp only [r, N]; rw [one_sub_div hN_pos.ne']; ring
      rw [ha0, hb_tsum] at hlin
      have h1r_ne : 1 - r ≠ 0 := (sub_pos.mpr hr1).ne'
      have htsum_a : (∑' t, a t) = 1 / (1 - r) + S_next :=
        mul_left_cancel₀ h1r_ne (by rw [mul_add, mul_one_div_cancel h1r_ne, hlin])
      have h_one_div : 1 / (1 - r) =
          1 + ((q : ℝ) ^ i - 1) / ((q : ℝ) ^ k - (q : ℝ) ^ i) := by
        have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
        have hpow_ne : (q : ℝ) ^ k - (q : ℝ) ^ i ≠ 0 :=
          (sub_pos.mpr (pow_lt_pow_right₀ (by linarith) hik)).ne'
        dsimp only [r]
        rw [one_sub_div hN_pos.ne', one_div_div, hN_eq, hMi_eq, projectiveLength_cast hq k,
          projectiveLength_cast hq i, ← sub_div, div_div_div_cancel_right₀ hq1_pos.ne',
          one_add_div hpow_ne]
        ring
      refine ⟨ha_sum, ?_⟩
      change (∑' t, a t) = _
      rw [htsum_a, h_one_div]
      exact (Finset.sum_eq_sum_Ico_succ_bot hik
        (fun j ↦ 1 + ((q : ℝ) ^ j - 1) / ((q : ℝ) ^ k - (q : ℝ) ^ j))).symm

section
variable (F V)

/-- For the projective simplex code
$\mathcal{S}(F, V)$ over a finite field $F$ of size $q = |F|$ and a finite-dimensional vector
space $V$ of dimension $k = \dim_F(V)$,
$$\mathbb{E}[\mathcal{S}(F, V)] = k + \sum_{i=1}^k \frac{q^{i-1} - 1}{q^k - q^{i-1}}.$$ -/
theorem expectedReadsCode_simplexCode [Fintype F] [FiniteDimensional F V]
    [Fintype (Projectivization F V)] :
    expectedReadsCode (TauCeti.simplexCode F V) =
      simplexExpectedReadsFormula (Fintype.card F) (Module.finrank F V) := by
  rw [expectedReadsCode_def]
  simp_rw [← nonSpanningFromCount_bot]
  have htsum := (summable_and_tsum_nonSpanningFromCount (Module.finrank F V) (⊥ : Submodule F V)
    (by simp)).2
  rw [htsum, finrank_bot, simplexExpectedReadsFormula_def,
    Nat.Ico_zero_eq_range (Module.finrank F V), Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one]
  congr 1
  refine Finset.sum_bij (fun j _ ↦ j + 1) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ by omega)
    (fun i hi ↦ ?_) (fun _ _ ↦ by simp)
  · have hjk : j < Module.finrank F V := Finset.mem_range.mp hj
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · rcases Finset.mem_Icc.mp hi with ⟨_, _⟩
    exact ⟨i - 1, Finset.mem_range.mpr (by omega), by omega⟩

end

/-- Any linear code $\mathcal{C}$ monomially equivalent to $\mathcal{S}(F, V)$ (`[Nontrivial V]`)
has $\mathbb{E}[\mathcal{C}] = \mathrm{simplexExpectedReadsFormula}\,(|F|)\,(\dim_F V)$. -/
theorem expectedReadsCode_eq_simplexExpectedReadsFormula_of_isMonomialEquivalent
    {ι : Type*} [Fintype F] [FiniteDimensional F V] [Fintype ι] [Nontrivial V]
    {C : TauCeti.LinearCode F ι}
    (h : TauCeti.IsMonomialEquivalent (TauCeti.simplexCode F V) C) :
    expectedReadsCode C =
      simplexExpectedReadsFormula (Fintype.card F) (Module.finrank F V) := by
  have : Finite V := Module.finite_of_finite F
  let _ : Fintype (Projectivization F V) := Fintype.ofFinite _
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have _ : Nonempty (Projectivization F V) := ⟨Projectivization.mk F v hv⟩
  rw [← expectedReadsCode_eq_of_isMonomialEquivalent h, expectedReadsCode_simplexCode F V]

section
variable (F V)

/-- For any valid representative choice `rep : Projectivization F V → V` (`[Nontrivial V]`),
$\mathbb{E}[\mathcal{S}_{\mathrm{rep}}(F, V)]$ equals `simplexExpectedReadsFormula`. -/
theorem expectedReadsCode_simplexCodeWith [Fintype F] [FiniteDimensional F V]
    [Fintype (Projectivization F V)] [Nontrivial V]
    {rep : Projectivization F V → V}
    (hrep : ∀ p : Projectivization F V, ∃ hr : rep p ≠ 0, Projectivization.mk F (rep p) hr = p) :
    expectedReadsCode (TauCeti.simplexCodeWith F V rep) =
      simplexExpectedReadsFormula (Fintype.card F) (Module.finrank F V) :=
  expectedReadsCode_eq_simplexExpectedReadsFormula_of_isMonomialEquivalent
    (TauCeti.isMonomialEquivalent_simplexCodeWith F V hrep)

end

/-- Generator-matrix version of
`expectedReadsCode_eq_simplexExpectedReadsFormula_of_isMonomialEquivalent`: any full-row-rank
generator matrix $G$ of a code monomially equivalent to $\mathcal{S}(F, V)$ satisfies
$\mathbb{E}[G] = \mathrm{simplexExpectedReadsFormula}\,(|F|)\,(\dim_F V)$. -/
theorem expectedReadsMatrix_simplexCode {κ ι : Type*} [Fintype F] [FiniteDimensional F V]
    [Fintype κ] [Fintype ι] [Nontrivial V]
    {C : TauCeti.LinearCode F ι} {G : Matrix κ ι F}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row)
    (h : TauCeti.IsMonomialEquivalent (TauCeti.simplexCode F V) C) :
    expectedReadsMatrix G =
      simplexExpectedReadsFormula (Fintype.card F) (Module.finrank F V) := by
  rw [expectedReadsMatrix_eq_expectedReadsCode hG hli,
    expectedReadsCode_eq_simplexExpectedReadsFormula_of_isMonomialEquivalent h]

end SimplexCoverageDepth

/-! ### Section III, Example 1: Zero-column replacement and $[7, 3]_2$ simplex optimality -/

section ExampleOne

/-- If column $j_0$ of $G$ is zero and $G'$ agrees with $G$ on all columns $j \neq j_0$, then every
spanning column set of $G$ is also a spanning column set of $G'$. -/
theorem IsSpanningColSet.of_col_eq_zero_update {F κ ι : Type*} [Field F]
    {G G' : Matrix κ ι F} {j₀ : ι} (h0 : G.col j₀ = 0)
    (hother : ∀ j ≠ j₀, G'.col j = G.col j) {S : Finset ι}
    (hS : IsSpanningColSet G S) : IsSpanningColSet G' S := by
  rw [isSpanningColSet_def] at hS ⊢
  rw [← top_le_iff, ← hS, Submodule.span_le]
  rintro _ ⟨j, hj, rfl⟩
  by_cases hj₀ : j = j₀
  · subst hj₀; rw [h0]; exact Submodule.zero_mem _
  · rw [← hother j hj₀]; exact Submodule.subset_span ⟨j, hj, rfl⟩

/-- Replacing a zero column of $G$ can only increase $\alpha(G, s) \le \alpha(G', s)$. -/
theorem alphaMatrix_le_of_col_eq_zero {F κ ι : Type*} [Field F] [Fintype ι]
    {G G' : Matrix κ ι F} {j₀ : ι} (h0 : G.col j₀ = 0)
    (hother : ∀ j ≠ j₀, G'.col j = G.col j) (s : ℕ) :
    alphaMatrix G s ≤ alphaMatrix G' s := by
  classical
  rw [alphaMatrix_def, alphaMatrix_def]
  refine Finset.card_le_card fun S hS ↦ ?_
  rw [Finset.mem_filter] at hS ⊢
  exact ⟨hS.1, IsSpanningColSet.of_col_eq_zero_update h0 hother hS.2⟩

/-- Replacing a zero column of $G$ can only decrease the number of non-spanning draw sequences. -/
theorem nonSpanningDrawCount_le_of_col_eq_zero {F κ ι : Type*} [Field F] [Fintype ι]
    {G G' : Matrix κ ι F} {j₀ : ι} (h0 : G.col j₀ = 0)
    (hother : ∀ j ≠ j₀, G'.col j = G.col j) (t : ℕ) :
    nonSpanningDrawCount G' t ≤ nonSpanningDrawCount G t := by
  classical
  rw [nonSpanningDrawCount_def, nonSpanningDrawCount_def]
  refine Finset.card_le_card fun ω hω ↦ ?_
  rw [Finset.mem_filter] at hω ⊢
  exact ⟨hω.1, fun hG ↦ hω.2 (IsSpanningColSet.of_col_eq_zero_update h0 hother hG)⟩

private lemma linearIndependent_row_of_col_eq_zero_update {F κ ι : Type*} [Field F] [Finite κ]
    {G G' : Matrix κ ι F} {j₀ : ι} (h0 : G.col j₀ = 0) (hother : ∀ j ≠ j₀, G'.col j = G.col j)
    (hli : LinearIndependent F G.row) : LinearIndependent F G'.row := by
  let _ : Fintype κ := Fintype.ofFinite κ
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro c hc; refine hli c (funext fun j ↦ ?_)
  by_cases hj : j = j₀
  · subst hj; have hcol0 : ∀ i, G i j = 0 := congrFun h0; simp [Matrix.row, hcol0]
  · have hcol : ∀ i, G i j = G' i j := fun i ↦ (congrFun (hother j hj) i).symm
    simpa [Matrix.row, hcol] using congrFun hc j

/-- If $G$ has linearly independent rows and a zero column $G_{\cdot, j_0} = 0$, then replacing
column $j_0$ by any vector to form $G'$ yields $\mathbb{E}[G'] \le \mathbb{E}[G]$. -/
theorem expectedReadsMatrix_le_of_col_eq_zero {F κ ι : Type*} [Field F]
    [Finite κ] [Fintype ι] [Nonempty ι] {G G' : Matrix κ ι F} {j₀ : ι} (h0 : G.col j₀ = 0)
    (hother : ∀ j ≠ j₀, G'.col j = G.col j) (hli : LinearIndependent F G.row) :
    expectedReadsMatrix G' ≤ expectedReadsMatrix G := by
  let _ : Fintype κ := Fintype.ofFinite κ
  have hli' := linearIndependent_row_of_col_eq_zero_update h0 hother hli
  rw [expectedReadsMatrix_eq_sub_sum_alphaMatrix (Matrix.isGeneratorMatrix_generatedBy G') hli',
    expectedReadsMatrix_eq_sub_sum_alphaMatrix (Matrix.isGeneratorMatrix_generatedBy G) hli]
  gcongr with s _; exact_mod_cast alphaMatrix_le_of_col_eq_zero h0 hother s

/-- Scoped `Fintype` instance on $\mathbb{P}(\mathbb{F}_2^m)$ induced by
`TauCeti.nonzeroBitVecEquivProj`. -/
noncomputable scoped instance instFintypeProjectivizationFinZModTwo (m : ℕ) :
    Fintype (Projectivization (ZMod 2) (Fin m → ZMod 2)) :=
  Fintype.ofEquiv _ (TauCeti.nonzeroBitVecEquivProj m)

/-- For the $[7, 3]_2$ binary simplex code $\mathcal{S}(\mathbb{F}_2, \mathbb{F}_2^3)$,
$\mathbb{E}[\mathcal{S}(\mathbb{F}_2, \mathbb{F}_2^3)] = 47 / 12$. -/
theorem expectedReadsCode_simplexCode_fin_three_zmod_two :
    expectedReadsCode (TauCeti.simplexCode (ZMod 2) (Fin 3 → ZMod 2)) = 47 / 12 := by
  rw [expectedReadsCode_simplexCode (ZMod 2) (Fin 3 → ZMod 2), ZMod.card,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin, simplexExpectedReadsFormula_def]
  norm_num [Finset.sum_Icc_succ_top]

/-- Any $[7, 3]_2$ linear code $\mathcal{C}$ satisfying $\alpha(\mathcal{C}, 3) \le 24$ and
$\alpha(\mathcal{C}, 4) \le 33$ has $\mathbb{E}[\mathcal{C}] \ge 17 / 4$. -/
theorem seventeen_div_four_le_expectedReadsCode_of_alphaCode_le
    {ι : Type*} [Fintype ι] {C : TauCeti.LinearCode (ZMod 2) ι}
    (hcard : Fintype.card ι = 7) (hdim : Module.finrank (ZMod 2) C = 3)
    (ha3 : alphaCode C 3 ≤ 24) (ha4 : alphaCode C 4 ≤ 33) :
    (17 : ℝ) / 4 ≤ expectedReadsCode C := by
  have _ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have ha5 : alphaCode C 5 ≤ 21 := by
    have h := alphaCode_le_choose C 5; rw [hcard] at h; exact h.trans (by decide)
  have ha6 : alphaCode C 6 ≤ 7 := by
    have h := alphaCode_le_choose C 6; rw [hcard] at h; exact h.trans (by decide)
  have ha3' : (alphaCode C 3 : ℝ) ≤ 24 := by exact_mod_cast ha3
  have ha4' : (alphaCode C 4 : ℝ) ≤ 33 := by exact_mod_cast ha4
  have ha5' : (alphaCode C 5 : ℝ) ≤ 21 := by exact_mod_cast ha5
  have ha6' : (alphaCode C 6 : ℝ) ≤ 7 := by exact_mod_cast ha6
  rw [expectedReadsCode_eq_sub_sum_alphaCode C, hcard, hdim]
  have hsum : (∑ s ∈ Finset.Ico 3 7, (alphaCode C s : ℝ) / ((7 - 1).choose s : ℝ)) =
      (alphaCode C 3 : ℝ) / 20 + (alphaCode C 4 : ℝ) / 15 +
        (alphaCode C 5 : ℝ) / 6 + (alphaCode C 6 : ℝ) / 1 := by
    rw [Finset.sum_Ico_succ_top (by decide : 3 ≤ 6), Finset.sum_Ico_succ_top (by decide : 3 ≤ 5),
      Finset.sum_Ico_succ_top (by decide : 3 ≤ 4), Finset.sum_Ico_succ_top (by decide : 3 ≤ 3),
      Finset.Ico_self, Finset.sum_empty, zero_add,
      show Nat.choose 6 3 = 20 by decide, show Nat.choose 6 4 = 15 by decide,
      show Nat.choose 6 5 = 6 by decide, show Nat.choose 6 6 = 1 by decide]
    push_cast; ring
  have hharm : (harmonic 7 : ℝ) = 363 / 140 := by norm_num [harmonic, Finset.sum_range_succ]
  rw [hsum, hharm]; linarith

private def isIndepTriple (w x y : Fin 3 → ZMod 2) : Bool :=
  decide (w ≠ 0 ∧ x ≠ 0 ∧ y ≠ 0 ∧ w ≠ x ∧ w ≠ y ∧ x ≠ y ∧ x + y ≠ w)

private def pairToFin4 (a b : ZMod 2) : Fin 4 := ⟨2 * (a.val % 2) + (b.val % 2), by omega⟩

private def cosetMap (w x : Fin 3 → ZMod 2) : Fin 4 :=
  if x = 0 ∨ x = w then 0
  else if w 0 ≠ 0 then pairToFin4 ((x + x 0 • w) 1) ((x + x 0 • w) 2)
  else if w 1 ≠ 0 then pairToFin4 ((x + x 1 • w) 0) ((x + x 1 • w) 2)
  else pairToFin4 ((x + x 2 • w) 0) ((x + x 2 • w) 1)

private def ok4 (x y : Fin 4) : ℕ := if x != 0 && y != 0 && x != y then 1 else 0

private lemma cosetMap_spec : ∀ (w x y : Fin 3 → ZMod 2),
    isIndepTriple w x y = true → ok4 (cosetMap w x) (cosetMap w y) = 1 := by decide

private lemma sum_ten_ok4_le_eight : ∀ (c₀ c₁ c₂ c₃ c₄ : Fin 4),
    ok4 c₀ c₁ + ok4 c₀ c₂ + ok4 c₀ c₃ + ok4 c₀ c₄ + ok4 c₁ c₂ + ok4 c₁ c₃ + ok4 c₁ c₄ +
      ok4 c₂ c₃ + ok4 c₂ c₄ + ok4 c₃ c₄ ≤ 8 := by decide

private def tenPairsFin5 : Finset (Fin 5 × Fin 5) :=
  {(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)}

private lemma powersetCard_two_fin_five :
    (Finset.univ : Finset (Fin 5)).powersetCard 2 =
      tenPairsFin5.image (fun p ↦ ({p.1, p.2} : Finset (Fin 5))) := by decide

private lemma sum_tenPairsFin5_eq (f : Fin 5 × Fin 5 → ℕ) :
    ∑ p ∈ tenPairsFin5, f p = f (0, 1) + f (0, 2) + f (0, 3) + f (0, 4) + f (1, 2) +
      f (1, 3) + f (1, 4) + f (2, 3) + f (2, 4) + f (3, 4) := by
  dsimp only [tenPairsFin5]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; omega

private lemma span_le_two_ne_top {s : Finset (Fin 3 → ZMod 2)} (hs : s.card ≤ 2) :
    Submodule.span (ZMod 2) (s : Set (Fin 3 → ZMod 2)) ≠ ⊤ := fun htop ↦ by
  have hle : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (s : Set (Fin 3 → ZMod 2))) ≤ 2 := by
    refine (finrank_span_le_card (s : Set (Fin 3 → ZMod 2))).trans ?_
    rw [Finset.toFinset_coe]; exact hs
  rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hle; omega

private lemma span_pair_ne_top (p q : Fin 3 → ZMod 2) :
    Submodule.span (ZMod 2) ({p, q} : Set (Fin 3 → ZMod 2)) ≠ ⊤ := by
  have hcoe : ({p, q} : Set (Fin 3 → ZMod 2)) = (({p, q} : Finset (Fin 3 → ZMod 2)) : Set _) := by
    simp
  rw [hcoe]; exact span_le_two_ne_top Finset.card_le_two

private lemma isIndepTriple_of_span_eq_top {w x y : Fin 3 → ZMod 2}
    (h : Submodule.span (ZMod 2) ({w, x, y} : Set (Fin 3 → ZMod 2)) = ⊤) :
    isIndepTriple w x y = true := by
  rw [isIndepTriple, decide_eq_true_iff]
  have hsub (p q : Fin 3 → ZMod 2)
      (h1 : w ∈ Submodule.span (ZMod 2) ({p, q} : Set (Fin 3 → ZMod 2)))
      (h2 : x ∈ Submodule.span (ZMod 2) ({p, q} : Set (Fin 3 → ZMod 2)))
      (h3 : y ∈ Submodule.span (ZMod 2) ({p, q} : Set (Fin 3 → ZMod 2))) : False := by
    apply span_pair_ne_top p q; rw [← top_le_iff, ← h, Submodule.span_le]
    rintro v (rfl | rfl | rfl) <;> assumption
  have hm1 (p q : Fin 3 → ZMod 2) : p ∈ Submodule.span (ZMod 2) ({p, q} : Set _) :=
    Submodule.subset_span (by simp)
  have hm2 (p q : Fin 3 → ZMod 2) : q ∈ Submodule.span (ZMod 2) ({p, q} : Set _) :=
    Submodule.subset_span (by simp)
  refine ⟨fun hw ↦ hsub x y (hw ▸ Submodule.zero_mem _) (hm1 x y) (hm2 x y),
    fun hx ↦ hsub w y (hm1 w y) (hx ▸ Submodule.zero_mem _) (hm2 w y),
    fun hy ↦ hsub w x (hm1 w x) (hm2 w x) (hy ▸ Submodule.zero_mem _),
    fun hwx ↦ hsub w y (hm1 w y) (hwx ▸ hm1 w y) (hm2 w y),
    fun hwy ↦ hsub w x (hm1 w x) (hm2 w x) (hwy ▸ hm1 w x),
    fun hxy ↦ hsub w x (hm1 w x) (hm2 w x) (hxy ▸ hm2 w x),
    fun hsum ↦ hsub x y (hsum ▸ Submodule.add_mem _ (hm1 x y) (hm2 x y)) (hm1 x y) (hm2 x y)⟩

private lemma card_filter_isSpanningColSet_insert_le_eight {ι : Type*} [DecidableEq ι]
    (G : Matrix (Fin 3) ι (ZMod 2)) [DecidablePred (IsSpanningColSet G)]
    (w : ι) {U₀ : Finset ι} (hU₀ : U₀.card = 5) :
    ((U₀.powersetCard 2).filter (fun A ↦ IsSpanningColSet G (insert w A))).card ≤ 8 := by
  have hcard_eq : Fintype.card (Fin 5) = Fintype.card U₀ := by
    rw [Fintype.card_fin, Fintype.card_coe, hU₀]
  let eU : Fin 5 ≃ U₀ := Fintype.equivOfCardEq hcard_eq
  let e : Fin 5 ↪ ι := eU.toEmbedding.trans (Function.Embedding.subtype _)
  let g : Fin 5 → Fin 4 := fun i ↦ cosetMap (G.col w) (G.col (e i))
  have hU₀_eq : (Finset.univ : Finset (Fin 5)).map e = U₀ := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, e, Function.Embedding.trans_apply,
      Equiv.toEmbedding_apply, Function.Embedding.coe_subtype]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (eU i).2, fun hx ↦ ⟨eU.symm ⟨x, hx⟩, by simp⟩⟩
  rw [← hU₀_eq, Finset.powersetCard_map, Finset.filter_map, Finset.card_map,
    powersetCard_two_fin_five, Finset.filter_image]
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  have hle : (∑ p ∈ tenPairsFin5,
      if IsSpanningColSet G (insert w ((Finset.mapEmbedding e).toEmbedding {p.1, p.2}))
      then 1 else 0) ≤
      ∑ p ∈ tenPairsFin5, ok4 (g p.1) (g p.2) := by
    refine Finset.sum_le_sum fun p _ ↦ ?_
    split_ifs with hspan
    · rw [isSpanningColSet_def] at hspan
      have hset_eq :
          G.col '' (↑(insert w ((Finset.mapEmbedding e).toEmbedding {p.1, p.2})) : Set ι) =
            ({G.col w, G.col (e p.1), G.col (e p.2)} : Set (Fin 3 → ZMod 2)) := by
        simp [Set.image_insert_eq]
      rw [hset_eq] at hspan
      exact le_of_eq (cosetMap_spec (G.col w) (G.col (e p.1)) (G.col (e p.2))
        (isIndepTriple_of_span_eq_top hspan)).symm
    · exact Nat.zero_le _
  refine hle.trans ?_
  rw [sum_tenPairsFin5_eq]
  exact sum_ten_ok4_le_eight (g 0) (g 1) (g 2) (g 3) (g 4)

private lemma isSpanningColSet_insert_congr {ι : Type*} [DecidableEq ι]
    {G : Matrix (Fin 3) ι (ZMod 2)} {j₀ j₁ : ι} (hcol : G.col j₀ = G.col j₁)
    (A : Finset ι) :
    IsSpanningColSet G (insert j₁ A) ↔ IsSpanningColSet G (insert j₀ A) := by
  rw [isSpanningColSet_def, isSpanningColSet_def]
  have himg : G.col '' (↑(insert j₁ A) : Set ι) = G.col '' (↑(insert j₀ A) : Set ι) := by
    simp [Set.image_insert_eq, hcol]
  rw [himg]

private lemma not_isSpanningColSet_of_mem_of_mem_of_card_three {ι : Type*}
    {G : Matrix (Fin 3) ι (ZMod 2)} {j₀ j₁ : ι} (hne : j₀ ≠ j₁) (hcol : G.col j₀ = G.col j₁)
    {S : Finset ι} (hScard : S.card = 3) (hj₀ : j₀ ∈ S) (hj₁ : j₁ ∈ S) :
    ¬ IsSpanningColSet G S := by
  classical
  rw [← Finset.insert_erase hj₁, isSpanningColSet_insert_congr hcol,
    Finset.insert_eq_of_mem (Finset.mem_erase.mpr ⟨hne, hj₀⟩), isSpanningColSet_def,
    ← Finset.coe_image]
  exact span_le_two_ne_top (Finset.card_image_le.trans (by
    rw [Finset.card_erase_of_mem hj₁, hScard]))

private lemma alphaMatrix_bounds_of_col_eq {ι : Type*} [Fintype ι]
    (G : Matrix (Fin 3) ι (ZMod 2)) (hcard : Fintype.card ι = 7)
    {j₀ j₁ : ι} (hne : j₀ ≠ j₁) (hcol : G.col j₀ = G.col j₁) :
    alphaMatrix G 3 ≤ 24 ∧ alphaMatrix G 4 ≤ 33 := by
  classical
  let W : Finset ι := (Finset.univ : Finset ι).erase j₁
  let U : Finset ι := W.erase j₀
  have hW_card : W.card = 6 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j₁), Finset.card_univ, hcard]
  have hj₀W : j₀ ∈ W := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j₀⟩
  have hU_card : U.card = 5 := by rw [Finset.card_erase_of_mem hj₀W, hW_card]
  have hm₂ : ((U.powersetCard 2).filter (fun A ↦ IsSpanningColSet G (insert j₀ A))).card ≤ 8 := by
    convert card_filter_isSpanningColSet_insert_le_eight G j₀ hU_card
  have hmW_mul : ((W.powersetCard 3).filter (IsSpanningColSet G)).card * 3 ≤ 48 := by
    calc ((W.powersetCard 3).filter (IsSpanningColSet G)).card * 3
        = ∑ _S ∈ (W.powersetCard 3).filter (IsSpanningColSet G), 3 := by
          rw [Finset.sum_const, smul_eq_mul]
      _ = ∑ S ∈ (W.powersetCard 3).filter (IsSpanningColSet G), S.card :=
          Finset.sum_congr rfl fun S hS ↦
            (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2.symm
      _ = ∑ S ∈ (W.powersetCard 3).filter (IsSpanningColSet G),
            ∑ w ∈ W, if w ∈ S then 1 else 0 := by
          refine Finset.sum_congr rfl fun S hS ↦ ?_
          have hSW : S ⊆ W := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).1
          rw [← Finset.card_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr hSW, Finset.card_eq_sum_ones]
      _ = ∑ w ∈ W,
            (((W.powersetCard 3).filter (IsSpanningColSet G)).filter (fun S ↦ w ∈ S)).card := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
      _ = ∑ w ∈ W,
            (((W.erase w).powersetCard 2).filter
              (fun A ↦ IsSpanningColSet G (insert w A))).card := by
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          refine Finset.card_bij (fun (S : Finset ι) _ ↦ S.erase w) ?_ ?_ ?_
          · intro S hS
            rcases Finset.mem_filter.mp hS with ⟨hS_filt, hwS⟩
            rcases Finset.mem_filter.mp hS_filt with ⟨hS_pow, hS_span⟩
            rcases Finset.mem_powersetCard.mp hS_pow with ⟨hSW, hScard⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
              ⟨Finset.erase_subset_erase w hSW, by rw [Finset.card_erase_of_mem hwS, hScard]⟩, ?_⟩
            rwa [Finset.insert_erase hwS]
          · intro S₁ hS₁ S₂ hS₂ h12
            rw [← Finset.insert_erase (Finset.mem_filter.mp hS₁).2,
              ← Finset.insert_erase (Finset.mem_filter.mp hS₂).2, h12]
          · intro A hA
            rcases Finset.mem_filter.mp hA with ⟨hA_pow, hA_span⟩
            rcases Finset.mem_powersetCard.mp hA_pow with ⟨hAW, hAcard⟩
            have hwA : w ∉ A := fun h ↦ Finset.notMem_erase w W (hAW h)
            refine ⟨insert w A, Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
                ⟨Finset.insert_subset_iff.mpr ⟨hw, hAW.trans (Finset.erase_subset w W)⟩,
                  by rw [Finset.card_insert_of_notMem hwA, hAcard]⟩, hA_span⟩,
                Finset.mem_insert_self w A⟩, Finset.erase_insert hwA⟩
      _ ≤ ∑ _w ∈ W, 8 := Finset.sum_le_sum fun w hw ↦ by
          have hWw : (W.erase w).card = 5 := by rw [Finset.card_erase_of_mem hw, hW_card]
          convert card_filter_isSpanningColSet_insert_le_eight G w hWw
      _ = 48 := by rw [Finset.sum_const, hW_card]; rfl
  have hmW : ((W.powersetCard 3).filter (IsSpanningColSet G)).card ≤ 16 := by omega
  refine ⟨?_, ?_⟩
  · rw [alphaMatrix_def]
    let F₃ := ((Finset.univ : Finset ι).powersetCard 3).filter (IsSpanningColSet G)
    have hsplit := Finset.card_filter_add_card_filter_not (s := F₃) (fun S ↦ j₁ ∈ S)
    have h_not_j₁ : (F₃.filter (fun S ↦ j₁ ∉ S)).card ≤
        ((W.powersetCard 3).filter (IsSpanningColSet G)).card := by
      refine Finset.card_le_card fun S hS ↦ ?_
      rcases Finset.mem_filter.mp hS with ⟨hSF₃, hj₁S⟩
      rcases Finset.mem_filter.mp hSF₃ with ⟨hSpow, hSspan⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨fun x hx ↦ Finset.mem_erase.mpr ⟨fun h ↦ hj₁S (h ▸ hx), Finset.mem_univ x⟩,
          (Finset.mem_powersetCard.mp hSpow).2⟩, hSspan⟩
    have h_j₁ : (F₃.filter (fun S ↦ j₁ ∈ S)).card ≤
        ((U.powersetCard 2).filter (fun A ↦ IsSpanningColSet G (insert j₀ A))).card := by
      have hsub : (F₃.filter (fun S ↦ j₁ ∈ S)).card ≤
          ((U.powersetCard 2).filter (fun A ↦ IsSpanningColSet G (insert j₁ A))).card := by
        refine Finset.card_le_card_of_injOn (fun S ↦ S.erase j₁) (fun S hS ↦ ?_)
          (fun S₁ hS₁ S₂ hS₂ h12 ↦ ?_)
        · rcases Finset.mem_filter.mp hS with ⟨hSF₃, hj₁S⟩
          rcases Finset.mem_filter.mp hSF₃ with ⟨hSpow, hSspan⟩
          rcases Finset.mem_powersetCard.mp hSpow with ⟨_, hScard⟩
          have hj₀S : j₀ ∉ S := fun hj₀S ↦
            not_isSpanningColSet_of_mem_of_mem_of_card_three hne hcol hScard hj₀S hj₁S hSspan
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard]
          refine ⟨⟨fun x hx ↦ ?_, by rw [Finset.card_erase_of_mem hj₁S, hScard]⟩,
            by rwa [Finset.insert_erase hj₁S]⟩
          rcases Finset.mem_erase.mp hx with ⟨hx₁, hxS⟩
          exact Finset.mem_erase.mpr ⟨fun h ↦ hj₀S (h ▸ hxS),
            Finset.mem_erase.mpr ⟨hx₁, Finset.mem_univ x⟩⟩
        · dsimp only at h12
          rw [← Finset.insert_erase (Finset.mem_filter.mp hS₁).2,
            ← Finset.insert_erase (Finset.mem_filter.mp hS₂).2, h12]
      refine hsub.trans (le_of_eq (congrArg Finset.card (Finset.filter_congr fun A _ ↦ ?_)))
      exact isSpanningColSet_insert_congr hcol A
    change F₃.card ≤ 24; omega
  · rw [alphaMatrix_def]
    let P₄ := (Finset.univ : Finset ι).powersetCard 4
    let F₄ := P₄.filter (IsSpanningColSet G)
    have hsplit := Finset.card_filter_add_card_filter_not (s := F₄) (fun S ↦ j₀ ∈ S ∧ j₁ ∈ S)
    have hP₄_card : P₄.card = 35 := by
      rw [Finset.card_powersetCard, Finset.card_univ, hcard]; decide
    have hmaps_U2 : ∀ {S : Finset ι}, S ∈ P₄ → j₀ ∈ S → j₁ ∈ S →
        (S.erase j₁).erase j₀ ∈ U.powersetCard 2 := fun hSpow hj₀S hj₁S ↦ by
      refine Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_, ?_⟩
      · rcases Finset.mem_erase.mp hx with ⟨hx₀, hx'⟩
        exact Finset.mem_erase.mpr ⟨hx₀, Finset.mem_erase.mpr
          ⟨(Finset.mem_erase.mp hx').1, Finset.mem_univ x⟩⟩
      · rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, hj₀S⟩),
          Finset.card_erase_of_mem hj₁S, (Finset.mem_powersetCard.mp hSpow).2]
    have hinj_U2 : ∀ {S₁ S₂ : Finset ι}, j₀ ∈ S₁ → j₁ ∈ S₁ → j₀ ∈ S₂ → j₁ ∈ S₂ →
        (S₁.erase j₁).erase j₀ = (S₂.erase j₁).erase j₀ → S₁ = S₂ := by
      intro S₁ S₂ hj₀_1 hj₁_1 hj₀_2 hj₁_2 h12
      have h1 : S₁.erase j₁ = S₂.erase j₁ := by
        rw [← Finset.insert_erase (Finset.mem_erase.mpr ⟨hne, hj₀_1⟩),
          ← Finset.insert_erase (Finset.mem_erase.mpr ⟨hne, hj₀_2⟩), h12]
      rw [← Finset.insert_erase hj₁_1, ← Finset.insert_erase hj₁_2, h1]
    have hP₄_both : (P₄.filter (fun S ↦ j₀ ∈ S ∧ j₁ ∈ S)).card = 10 := by
      have hU2 : (U.powersetCard 2).card = 10 := by
        rw [Finset.card_powersetCard, hU_card]; decide
      rw [← hU2]
      refine Finset.card_bij (fun (S : Finset ι) _ ↦ (S.erase j₁).erase j₀)
        (fun S hS ↦ by
          rcases Finset.mem_filter.mp hS with ⟨hSpow, hj₀S, hj₁S⟩
          exact hmaps_U2 hSpow hj₀S hj₁S)
        (fun S₁ hS₁ S₂ hS₂ h12 ↦
          hinj_U2 (Finset.mem_filter.mp hS₁).2.1 (Finset.mem_filter.mp hS₁).2.2
            (Finset.mem_filter.mp hS₂).2.1 (Finset.mem_filter.mp hS₂).2.2 h12) ?_
      intro A hA
      rcases Finset.mem_powersetCard.mp hA with ⟨hAU, hAcard⟩
      have hj₀A : j₀ ∉ A := fun h ↦ Finset.notMem_erase j₀ W (hAU h)
      have hj₁A : j₁ ∉ A := fun h ↦ Finset.notMem_erase j₁ Finset.univ
        (Finset.erase_subset j₀ W (hAU h))
      have hj₁_ins : j₁ ∉ insert j₀ A := by simp [hne.symm, hj₁A]
      refine ⟨insert j₁ (insert j₀ A), Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
          ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self j₀ A),
            Finset.mem_insert_self j₁ _⟩⟩, ?_⟩
      · rw [Finset.card_insert_of_notMem hj₁_ins, Finset.card_insert_of_notMem hj₀A, hAcard]
      · rw [Finset.erase_insert hj₁_ins, Finset.erase_insert hj₀A]
    have h_not_both : (F₄.filter (fun S ↦ ¬ (j₀ ∈ S ∧ j₁ ∈ S))).card ≤ 25 := by
      have hle : (F₄.filter (fun S ↦ ¬ (j₀ ∈ S ∧ j₁ ∈ S))).card ≤
          (P₄.filter (fun S ↦ ¬ (j₀ ∈ S ∧ j₁ ∈ S))).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
      have hPsplit := Finset.card_filter_add_card_filter_not (s := P₄) (fun S ↦ j₀ ∈ S ∧ j₁ ∈ S)
      omega
    have h_both : (F₄.filter (fun S ↦ j₀ ∈ S ∧ j₁ ∈ S)).card ≤
        ((U.powersetCard 2).filter (fun A ↦ IsSpanningColSet G (insert j₀ A))).card := by
      refine Finset.card_le_card_of_injOn (fun S ↦ (S.erase j₁).erase j₀) (fun S hS ↦ ?_)
        (fun S₁ hS₁ S₂ hS₂ h12 ↦
          hinj_U2 (Finset.mem_filter.mp hS₁).2.1 (Finset.mem_filter.mp hS₁).2.2
            (Finset.mem_filter.mp hS₂).2.1 (Finset.mem_filter.mp hS₂).2.2 h12)
      rcases Finset.mem_filter.mp hS with ⟨hSF₄, hj₀S, hj₁S⟩
      rcases Finset.mem_filter.mp hSF₄ with ⟨hSpow, hSspan⟩
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨hmaps_U2 hSpow hj₀S hj₁S, ?_⟩
      rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hne, hj₀S⟩)]
      have h1 : IsSpanningColSet G (insert j₁ (S.erase j₁)) := by rwa [Finset.insert_erase hj₁S]
      have h2 := (isSpanningColSet_insert_congr hcol (S.erase j₁)).mp h1
      rwa [Finset.insert_eq_of_mem (Finset.mem_erase.mpr ⟨hne, hj₀S⟩)] at h2
    change F₄.card ≤ 33; omega

private lemma isMonomialEquivalent_simplexCode_of_col_ne_zero_and_injective
    {ι : Type*} [Fintype ι] {C : TauCeti.LinearCode (ZMod 2) ι}
    {G : Matrix (Fin 3) ι (ZMod 2)} (hcard : Fintype.card ι = 7)
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent (ZMod 2) G.row)
    (hcol_ne : ∀ j : ι, G.col j ≠ 0) (hinj : Function.Injective G.col) :
    TauCeti.IsMonomialEquivalent (TauCeti.simplexCode (ZMod 2) (Fin 3 → ZMod 2)) C := by
  let f : ι → TauCeti.NonzeroBitVec 3 := fun j ↦ ⟨G.col j, hcol_ne j⟩
  have hf_inj : Function.Injective f := fun _ _ h ↦ hinj (congrArg Subtype.val h)
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hf_inj, by rw [hcard, TauCeti.card_nonzeroBitVec]; rfl⟩
  let e : ι ≃ Projectivization (ZMod 2) (Fin 3 → ZMod 2) :=
    (Equiv.ofBijective f hf_bij).trans (TauCeti.nonzeroBitVecEquivProj 3)
  have he_rep : ∀ j : ι, (e j).rep = G.col j := fun j ↦
    congrArg Subtype.val ((TauCeti.nonzeroBitVecEquivProj 3).symm_apply_apply (f j))
  let φ_map : (Projectivization (ZMod 2) (Fin 3 → ZMod 2) → ZMod 2) ≃ₗ[ZMod 2] (ι → ZMod 2) :=
    TauCeti.monomialEquiv 1 e.symm
  let D : TauCeti.LinearCode (ZMod 2) ι :=
    (TauCeti.simplexCode (ZMod 2) (Fin 3 → ZMod 2)).map (φ_map : _ →ₗ[ZMod 2] (ι → ZMod 2))
  have hCD : C ≤ D := by
    rw [TauCeti.LinearCode.isGeneratorMatrix_def] at hG; rw [← hG]; intro w hw
    rw [Matrix.mem_generatedBy_iff] at hw; obtain ⟨a, rfl⟩ := hw
    let ψ : Module.Dual (ZMod 2) (Fin 3 → ZMod 2) :=
      { toFun := fun v ↦ a ⬝ᵥ v
        map_add' := fun u v ↦ dotProduct_add a u v
        map_smul' := fun c v ↦ by simp [dotProduct_smul, smul_eq_mul] }
    refine Submodule.mem_map.mpr ⟨TauCeti.projectiveEvalLinearMap (ZMod 2) (Fin 3 → ZMod 2) ψ,
      (TauCeti.mem_simplexCode _ _).mpr ⟨ψ, rfl⟩, funext fun j ↦ ?_⟩
    simp only [LinearEquiv.coe_coe, φ_map, TauCeti.monomialEquiv_apply, Equiv.symm_symm,
      Pi.one_apply, Units.val_one, one_mul, TauCeti.projectiveEvalLinearMap_apply,
      LinearMap.coe_mk, AddHom.coe_mk, ψ, he_rep j]; rfl
  have hC_dim : Module.finrank (ZMod 2) C = 3 := by
    rw [← TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent hG hli,
      Fintype.card_fin]
  have hD_dim : Module.finrank (ZMod 2) D = 3 := by
    dsimp only [D]
    rw [LinearEquiv.finrank_map_eq, TauCeti.finrank_simplexCode,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  exact TauCeti.isMonomialEquivalent_iff.mpr
    ⟨1, e.symm, (Submodule.eq_of_le_of_finrank_eq hCD (by omega)).symm⟩

/-- For any $[7, 3]_2$ linear code $\mathcal{C}$ that is not monomially equivalent to the
$[7, 3]_2$ binary simplex code $\mathcal{S}(\mathbb{F}_2, \mathbb{F}_2^3)$,
$\alpha(\mathcal{C}, 3) \le 24$ and $\alpha(\mathcal{C}, 4) \le 33$. -/
theorem alphaCode_le_of_not_isMonomialEquivalent_simplexCode
    {ι : Type*} [Fintype ι] {C : TauCeti.LinearCode (ZMod 2) ι}
    (hcard : Fintype.card ι = 7) (hdim : Module.finrank (ZMod 2) C = 3)
    (hnot : ¬ TauCeti.IsMonomialEquivalent (TauCeti.simplexCode (ZMod 2) (Fin 3 → ZMod 2)) C) :
    alphaCode C 3 ≤ 24 ∧ alphaCode C 4 ≤ 33 := by
  classical
  let b : Module.Basis (Fin 3) (ZMod 2) C := Module.finBasisOfFinrankEq (ZMod 2) C hdim
  let G : Matrix (Fin 3) ι (ZMod 2) := fun i j ↦ (b i).1 j
  have hli : LinearIndependent (ZMod 2) G.row := b.linearIndependent.map' C.subtype C.ker_subtype
  have hG : C.IsGeneratorMatrix G := by
    rw [TauCeti.LinearCode.isGeneratorMatrix_def]
    have hle : G.generatedBy ≤ C := by
      intro w hw; rw [Matrix.mem_generatedBy_iff] at hw; obtain ⟨a, rfl⟩ := hw
      have hsum : a ᵥ* G = ∑ i : Fin 3, a i • (b i).1 := by
        ext j; simp [G, Matrix.vecMul, dotProduct]
      rw [hsum]; exact Submodule.sum_mem C fun i _ ↦ Submodule.smul_mem C (a i) (b i).2
    have hG_dim : Module.finrank (ZMod 2) G.generatedBy = 3 := by
      have h1 := TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
        (Matrix.isGeneratorMatrix_generatedBy G) hli
      rw [Fintype.card_fin] at h1; exact h1.symm
    exact Submodule.eq_of_le_of_finrank_eq hle (by omega)
  rw [← alphaMatrix_eq_alphaCode hG hli 3, ← alphaMatrix_eq_alphaCode hG hli 4]
  by_cases hzero : ∃ j₀ : ι, G.col j₀ = 0
  · obtain ⟨j₀, hj₀⟩ := hzero
    have h_erase : ((Finset.univ : Finset ι).erase j₀).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ j₀),
        Finset.card_univ, hcard]; omega
    obtain ⟨j₁, hj₁⟩ := h_erase
    have hne : j₀ ≠ j₁ := (Finset.mem_erase.mp hj₁).1.symm
    let G' : Matrix (Fin 3) ι (ZMod 2) := fun i j ↦ if j = j₀ then G i j₁ else G i j
    have hother : ∀ j ≠ j₀, G'.col j = G.col j := fun j hj ↦ by
      ext i; change (if j = j₀ then G i j₁ else G i j) = G i j; simp [hj]
    have hcol' : G'.col j₀ = G'.col j₁ := by
      ext i; change (if j₀ = j₀ then G i j₁ else G i j₀) = (if j₁ = j₀ then G i j₁ else G i j₁)
      simp
    rcases alphaMatrix_bounds_of_col_eq G' hcard hne hcol' with ⟨h3', h4'⟩
    exact ⟨(alphaMatrix_le_of_col_eq_zero hj₀ hother 3).trans h3',
      (alphaMatrix_le_of_col_eq_zero hj₀ hother 4).trans h4'⟩
  · push Not at hzero
    have hnot_inj : ¬ Function.Injective G.col := fun hinj ↦
      hnot (isMonomialEquivalent_simplexCode_of_col_ne_zero_and_injective hcard hG hli hzero hinj)
    unfold Function.Injective at hnot_inj; push Not at hnot_inj
    obtain ⟨j₀, j₁, hcol, hne⟩ := hnot_inj
    exact alphaMatrix_bounds_of_col_eq G hcard hne hcol

/-- Every $[7, 3]_2$ linear code $\mathcal{C}$ that is not monomially equivalent to the $[7, 3]_2$
binary simplex code satisfies $\mathbb{E}[\mathcal{C}] \ge 17 / 4$. -/
theorem seventeen_div_four_le_expectedReadsCode_of_not_isMonomialEquivalent_simplexCode
    {ι : Type*} [Fintype ι] {C : TauCeti.LinearCode (ZMod 2) ι}
    (hcard : Fintype.card ι = 7) (hdim : Module.finrank (ZMod 2) C = 3)
    (hnot : ¬ TauCeti.IsMonomialEquivalent (TauCeti.simplexCode (ZMod 2) (Fin 3 → ZMod 2)) C) :
    (17 : ℝ) / 4 ≤ expectedReadsCode C := by
  rcases alphaCode_le_of_not_isMonomialEquivalent_simplexCode hcard hdim hnot with ⟨ha3, ha4⟩
  exact seventeen_div_four_le_expectedReadsCode_of_alphaCode_le hcard hdim ha3 ha4

/-- The minimum expected number of reads over all $[7, 3]_2$ codes is $47 / 12$, attained by the
$[7, 3]_2$ binary simplex code. -/
theorem optimalExpectedReads_seven_three_zmod_two :
    optimalExpectedReads (ZMod 2) 7 3 = 47 / 12 := by
  have hcard_P : Fintype.card (Projectivization (ZMod 2) (Fin 3 → ZMod 2)) = 7 := by
    rw [Fintype.card_congr (TauCeti.nonzeroBitVecEquivProj 3).symm, TauCeti.card_nonzeroBitVec]; rfl
  let e : Fin 7 ≃ Projectivization (ZMod 2) (Fin 3 → ZMod 2) :=
    (Fintype.equivFinOfCardEq hcard_P).symm
  let C₀ : TauCeti.LinearCode (ZMod 2) (Fin 7) :=
    TauCeti.reindex (TauCeti.simplexCode (ZMod 2) (Fin 3 → ZMod 2)) e
  have hC₀_mono : TauCeti.IsMonomialEquivalent
      (TauCeti.simplexCode (ZMod 2) (Fin 3 → ZMod 2)) C₀ :=
    (TauCeti.isPermutationEquivalent_reindex _ _).symm.isMonomialEquivalent
  have hC₀_dim : Module.finrank (ZMod 2) C₀ = 3 := by
    dsimp only [C₀]
    rw [TauCeti.finrank_reindex, TauCeti.finrank_simplexCode,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have _ : Nonempty (Projectivization (ZMod 2) (Fin 3 → ZMod 2)) :=
    Fintype.card_pos_iff.mp (by omega)
  have hC₀_exp : expectedReadsCode C₀ = 47 / 12 := by
    rw [← expectedReadsCode_eq_of_isMonomialEquivalent hC₀_mono,
      expectedReadsCode_simplexCode_fin_three_zmod_two]
  apply le_antisymm
  · have hle := optimalExpectedReads_le_expectedReadsCode C₀; rwa [hC₀_dim, hC₀_exp] at hle
  · obtain ⟨C, hC_dim, hC_opt⟩ :=
      exists_code_optimalExpectedReads (F := ZMod 2) (n := 7) (k := 3) (by decide)
    rw [← hC_opt]
    by_cases hmono : TauCeti.IsMonomialEquivalent
        (TauCeti.simplexCode (ZMod 2) (Fin 3 → ZMod 2)) C
    · rw [← expectedReadsCode_eq_of_isMonomialEquivalent hmono,
        expectedReadsCode_simplexCode_fin_three_zmod_two]
    · have h17 := seventeen_div_four_le_expectedReadsCode_of_not_isMonomialEquivalent_simplexCode
        (Fintype.card_fin 7) hC_dim hmono
      linarith

end ExampleOne

/-! ### Section V, Theorem 4: Closed-form expected coverage depth of Hamming codes -/

section HammingCoverageDepth

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [Fintype (Projectivization F V)]

private noncomputable def indepSubsets (l : ℕ) : Finset (Finset (Projectivization F V)) := by
  classical
  exact ((Finset.univ : Finset (Projectivization F V)).powersetCard l).filter
    (fun S ↦ Module.finrank F (spanRep S) = l)

private noncomputable def indepTuples [DecidableEq (Projectivization F V)] (l : ℕ) :
    Finset (Fin l → Projectivization F V) := by
  classical
  exact (Finset.univ : Finset (Fin l → Projectivization F V)).filter
    (fun f ↦ Module.finrank F (spanRep (Finset.univ.image f)) = l)

private lemma mem_indepSubsets_iff {l : ℕ} {S : Finset (Projectivization F V)} :
    S ∈ indepSubsets (F := F) (V := V) l ↔ S.card = l ∧ Module.finrank F (spanRep S) = l := by
  unfold indepSubsets; simp

private lemma mem_indepTuples_iff [DecidableEq (Projectivization F V)]
    {l : ℕ} {f : Fin l → Projectivization F V} :
    f ∈ indepTuples (F := F) (V := V) l ↔
      Module.finrank F (spanRep (Finset.univ.image f)) = l := by
  unfold indepTuples; rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and]

attribute [irreducible] indepSubsets indepTuples

private lemma card_indepSubsets_eq_betaCode [FiniteDimensional F V]
    {l : ℕ} (hl : l ≤ Module.finrank F V) :
    (indepSubsets (F := F) (V := V) l).card =
      betaCode (TauCeti.simplexCode F V) (Module.finrank F V - l) l := by
  classical
  unfold indepSubsets; rw [betaCode_def]
  refine congrArg Finset.card (Finset.filter_congr fun S hS ↦ ?_)
  have hScard : S.card = l := (Finset.mem_powersetCard.mp hS).2
  have hle : Module.finrank F (spanRep S) ≤ l := (finrank_spanRep_le_card S).trans hScard.le
  rw [finrank_supportedSubcode_simplexCode_compl F V]; omega

private lemma card_indepTuples [DecidableEq (Projectivization F V)]
    [Fintype F] [FiniteDimensional F V] :
    ∀ {l : ℕ}, l ≤ Module.finrank F V →
      (indepTuples (F := F) (V := V) l).card =
        ∏ i ∈ Finset.range l,
          (projectiveLength (Fintype.card F) (Module.finrank F V) -
            projectiveLength (Fintype.card F) i)
  | 0, _ => by
      have h : indepTuples (F := F) (V := V) 0 = Finset.univ := by
        ext f; refine ⟨fun _ ↦ Finset.mem_univ f, fun _ ↦ ?_⟩
        have himg : (Finset.univ : Finset (Fin 0)).image f = ∅ := by simp
        rw [mem_indepTuples_iff, himg, spanRep_empty, finrank_bot]
      rw [h, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero, Finset.prod_range_zero]
  | l + 1, hle => by
      let e := finSuccEquiv (Projectivization F V) l
      have hiff : ∀ q : Projectivization F V × (Fin l → Projectivization F V),
          Module.finrank F
            ↥(spanRep (Finset.univ.image q.2) ⊔ Submodule.span F {q.1.rep}) = l + 1 ↔
          q.2 ∈ indepTuples (F := F) (V := V) l ∧
            q.1 ∈ (inSubspaceFinset (spanRep (Finset.univ.image q.2)))ᶜ := fun q ↦ by
        rw [mem_indepTuples_iff, Finset.mem_compl, mem_inSubspaceFinset_iff]
        have hW_le : Module.finrank F (spanRep (Finset.univ.image q.2)) ≤ l :=
          (finrank_spanRep_le_card _).trans (Finset.card_image_le.trans (by simp))
        by_cases hmem : q.1.rep ∈ spanRep (Finset.univ.image q.2)
        · rw [sup_span_rep_eq_self hmem]; exact ⟨by omega, fun h ↦ False.elim (h.2 hmem)⟩
        · rw [finrank_sup_span_rep_of_notMem hmem]
          exact ⟨fun h ↦ ⟨by omega, hmem⟩, fun h ↦ by omega⟩
      have hbij : (indepTuples (F := F) (V := V) (l + 1)).card =
          ((indepTuples (F := F) (V := V) l).sigma
            (fun f₀ ↦ (inSubspaceFinset (spanRep (Finset.univ.image f₀)))ᶜ)).card := by
        refine Finset.card_bij (fun f _ ↦ ⟨(e f).2, (e f).1⟩) (fun f hf ↦ ?_)
          (fun _ _ _ _ h12 ↦ e.injective
            (Prod.ext (eq_of_heq (Sigma.ext_iff.mp h12).2) (congrArg Sigma.fst h12))) ?_
        · rw [mem_indepTuples_iff, image_univ_finSuccEquiv f, spanRep_insert, sup_comm] at hf
          exact Finset.mem_sigma.mpr ((hiff (e f)).mp hf)
        · intro s hs
          rcases Finset.mem_sigma.mp hs with ⟨hs1, hs2⟩
          refine ⟨e.symm (s.2, s.1), ?_, by rw [e.apply_symm_apply]⟩
          rw [mem_indepTuples_iff, image_univ_finSuccEquiv (e.symm (s.2, s.1)),
            e.apply_symm_apply, spanRep_insert, sup_comm]
          exact (hiff (s.2, s.1)).mpr ⟨hs1, hs2⟩
      rw [hbij, Finset.card_sigma]
      have hfiber : ∀ f₀ ∈ indepTuples (F := F) (V := V) l,
          ((inSubspaceFinset (spanRep (Finset.univ.image f₀)))ᶜ).card =
            projectiveLength (Fintype.card F) (Module.finrank F V) -
              projectiveLength (Fintype.card F) l := fun f₀ hf₀ ↦ by
        rw [Finset.card_compl, card_projectivization_eq_projectiveLength F V,
          card_inSubspaceFinset, mem_indepTuples_iff.mp hf₀]
      rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, Finset.prod_range_succ,
        card_indepTuples (Nat.le_of_succ_le hle)]

private lemma card_filter_image_eq_factorial [DecidableEq (Projectivization F V)]
    {l : ℕ} {S : Finset (Projectivization F V)} (hS : S.card = l) :
    ((Finset.univ : Finset (Fin l → Projectivization F V)).filter
      (fun f ↦ Finset.univ.image f = S)).card = l.factorial := by
  have hcard_eq : Fintype.card (Fin l) = Fintype.card S := by
    rw [Fintype.card_fin, Fintype.card_coe, hS]
  let eS : Fin l ≃ S := Fintype.equivOfCardEq hcard_eq
  rw [show l.factorial = (Finset.univ : Finset (Equiv.Perm (Fin l))).card by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]]
  refine Finset.card_bij
    (fun f hf ↦
      let hfS : Finset.univ.image f = S := (Finset.mem_filter.mp hf).2
      let f' : Fin l → S := fun i ↦
        ⟨f i, by rw [← hfS]; exact Finset.mem_image_of_mem f (Finset.mem_univ i)⟩
      have hf'_surj : Function.Surjective f' := by
        rintro ⟨y, hy⟩; rw [← hfS, Finset.mem_image] at hy; obtain ⟨i, -, rfl⟩ := hy; exact ⟨i, rfl⟩
      (Equiv.ofBijective f'
        ((Fintype.bijective_iff_surjective_and_card f').mpr ⟨hf'_surj, hcard_eq⟩)).trans eS.symm)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h12 ↦ funext fun i ↦ by
      simpa [Equiv.trans_apply] using congrArg (Subtype.val ∘ eS) (Equiv.congr_fun h12 i)) ?_
  intro σ _
  let f : Fin l → Projectivization F V := fun i ↦ (eS (σ i)).1
  have hfS : Finset.univ.image f = S := by
    ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, f]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (eS (σ i)).2, fun hy ↦ ⟨σ.symm (eS.symm ⟨y, hy⟩), by simp⟩⟩
  refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfS⟩, ?_⟩
  ext i; simp [f]

private lemma card_indepTuples_eq_card_indepSubsets_mul_factorial
    [DecidableEq (Projectivization F V)] (l : ℕ) :
    (indepTuples (F := F) (V := V) l).card =
      (indepSubsets (F := F) (V := V) l).card * l.factorial := by
  have hmaps :
      (indepTuples (F := F) (V := V) l : Set (Fin l → Projectivization F V)).MapsTo
        (fun f ↦ Finset.univ.image f) (indepSubsets (F := F) (V := V) l) := fun f hf ↦ by
    rw [Finset.mem_coe, mem_indepTuples_iff] at hf; rw [Finset.mem_coe, mem_indepSubsets_iff]
    have hle1 := finrank_spanRep_le_card (Finset.univ.image f)
    have hle2 : (Finset.univ.image f).card ≤ l := Finset.card_image_le.trans (by simp)
    dsimp only; exact ⟨by omega, hf⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfiber : ∀ S ∈ indepSubsets (F := F) (V := V) l,
      ((indepTuples (F := F) (V := V) l).filter (fun f ↦ Finset.univ.image f = S)).card =
        l.factorial := fun S hS ↦ by
    rcases mem_indepSubsets_iff.mp hS with ⟨hScard, hSdim⟩
    have hfilter_eq :
        (indepTuples (F := F) (V := V) l).filter (fun f ↦ Finset.univ.image f = S) =
          (Finset.univ : Finset (Fin l → Projectivization F V)).filter
            (fun f ↦ Finset.univ.image f = S) := by
      ext f; simp only [Finset.mem_filter, mem_indepTuples_iff, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rw [h]; exact hSdim, h⟩⟩
    rw [hfilter_eq, card_filter_image_eq_factorial hScard]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]

section
variable (F V)

/-- Exact combinatorial identity
$\beta_{r - \ell}(\mathcal{S}(F, V), \ell) \cdot \ell! = \prod_{i=0}^{\ell-1} (n_r - n_i)$
for $0 \le \ell \le r = \dim_F(V)$. -/
theorem betaCode_simplexCode_mul_factorial [Fintype F] [FiniteDimensional F V]
    {l : ℕ} (hl : l ≤ Module.finrank F V) :
    betaCode (TauCeti.simplexCode F V) (Module.finrank F V - l) l * l.factorial =
      ∏ i ∈ Finset.range l,
        (projectiveLength (Fintype.card F) (Module.finrank F V) -
          projectiveLength (Fintype.card F) i) := by
  classical
  rw [← card_indepSubsets_eq_betaCode hl, ← card_indepTuples_eq_card_indepSubsets_mul_factorial,
    card_indepTuples hl]

/-- Real-cast closed formula for $\beta_{r - \ell}(\mathcal{S}(F, V), \ell)$: for
$0 \le \ell \le r = \dim_F(V)$,
$\beta_{r - \ell}(\mathcal{S}(F, V), \ell) = (\prod_{i=0}^{\ell-1} (q^r - q^i)/(q - 1)) / \ell!$. -/
theorem betaCode_simplexCode_cast [Fintype F] [FiniteDimensional F V]
    {l : ℕ} (hl : l ≤ Module.finrank F V) :
    (betaCode (TauCeti.simplexCode F V) (Module.finrank F V - l) l : ℝ) =
      (∏ i ∈ Finset.range l,
        (((Fintype.card F : ℝ) ^ (Module.finrank F V) - (Fintype.card F : ℝ) ^ i) /
          ((Fintype.card F : ℝ) - 1))) / (l.factorial : ℝ) := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l))]
  have hcast : ((betaCode (TauCeti.simplexCode F V)
      (Module.finrank F V - l) l * l.factorial : ℕ) : ℝ) =
      ((∏ i ∈ Finset.range l,
        (projectiveLength (Fintype.card F) (Module.finrank F V) -
          projectiveLength (Fintype.card F) i) : ℕ) : ℝ) := by
    exact_mod_cast betaCode_simplexCode_mul_factorial F V hl
  rw [Nat.cast_mul, Nat.cast_prod] at hcast; rw [hcast]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hil : i < l := Finset.mem_range.mp hi
  have hir : i ≤ Module.finrank F V := by omega
  have hle_len : projectiveLength (Fintype.card F) i ≤
      projectiveLength (Fintype.card F) (Module.finrank F V) := by
    rw [projectiveLength_eq_sum hq i, projectiveLength_eq_sum hq (Module.finrank F V)]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono hir)
  rw [Nat.cast_sub hle_len, projectiveLength_cast hq (Module.finrank F V),
    projectiveLength_cast hq i, ← sub_div]; ring

/-- For the projective Hamming code
$\mathcal{H}(F, V)$ of redundancy $r = \dim_F(V) \ge 1$ over a finite field $F$ of size $q = |F|$
and length $n = (q^r - 1)/(q - 1)$,
$$\mathbb{E}[\mathcal{H}(F, V)] = n H_n -
  \sum_{\ell=1}^r \frac{1}{\binom{n-1}{n-\ell}}
    \frac{\prod_{i=0}^{\ell-1} \frac{q^r - q^i}{q - 1}}{\ell!}.$$ -/
theorem expectedReadsCode_projectiveHammingCode [Fintype F] [FiniteDimensional F V]
    [Nontrivial V] :
    expectedReadsCode (TauCeti.projectiveHammingCode F V) =
      hammingExpectedReadsFormula (Fintype.card F) (Module.finrank F V) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have _ : Nonempty (Projectivization F V) := ⟨Projectivization.mk F v hv⟩
  let q := Fintype.card F
  let r := Module.finrank F V
  let n := projectiveLength q r
  have hr_le_n : r ≤ n := le_projectiveLength Fintype.one_lt_card r
  have hcard : Fintype.card (Projectivization F V) = n :=
    card_projectivization_eq_projectiveLength F V
  rw [expectedReadsCode_eq_sub_sum_alphaCode, TauCeti.finrank_projectiveHammingCode, hcard,
    hammingExpectedReadsFormula_def]
  congr 1
  refine Finset.sum_bij (fun s _ ↦ n - s)
    (fun s hs ↦ by
      rcases Finset.mem_Ico.mp hs with ⟨_, _⟩; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun s₁ hs₁ s₂ hs₂ _ ↦ by
      rcases Finset.mem_Ico.mp hs₁ with ⟨_, _⟩; rcases Finset.mem_Ico.mp hs₂ with ⟨_, _⟩; omega)
    (fun l hl ↦ by
      rcases Finset.mem_Icc.mp hl with ⟨_, _⟩
      exact ⟨n - l, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩) fun s hs ↦ ?_
  rcases Finset.mem_Ico.mp hs with ⟨hs1, hs2⟩
  have hks : Module.finrank F (TauCeti.projectiveHammingCode F V) ≤ s := by
    rw [TauCeti.finrank_projectiveHammingCode, hcard]; exact hs1
  have hsn : s ≤ Fintype.card (Projectivization F V) := by rw [hcard]; exact hs2.le
  rw [alphaCode_eq_betaCode_euclideanDual _ hks hsn, TauCeti.euclideanDual_projectiveHammingCode,
    TauCeti.finrank_projectiveHammingCode, hcard]
  have hsub1 : s - (n - r) = r - (n - s) := by omega
  have hsub2 : n - (n - s) = s := by omega
  rw [hsub1, hsub2, betaCode_simplexCode_cast F V (by omega), div_eq_inv_mul, one_div]

/-- Any linear code $\mathcal{C}$ monomially equivalent to $\mathcal{H}(F, V)$ (`[Nontrivial V]`)
has $\mathbb{E}[\mathcal{C}] = \mathrm{hammingExpectedReadsFormula}\,(|F|)\,(\dim_F V)$. -/
theorem expectedReadsCode_eq_hammingExpectedReadsFormula_of_isMonomialEquivalent
    {ι : Type*} [Fintype F] [FiniteDimensional F V] [Fintype ι] [Nontrivial V]
    {C : TauCeti.LinearCode F ι}
    (h : TauCeti.IsMonomialEquivalent (TauCeti.projectiveHammingCode F V) C) :
    expectedReadsCode C =
      hammingExpectedReadsFormula (Fintype.card F) (Module.finrank F V) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have _ : Nonempty (Projectivization F V) := ⟨Projectivization.mk F v hv⟩
  rw [← expectedReadsCode_eq_of_isMonomialEquivalent h, expectedReadsCode_projectiveHammingCode F V]

end

/-- For every redundancy $r \ge 1$, the binary
Hamming code $\mathcal{H}_r$ of length $2^r - 1$ satisfies
$\mathbb{E}[\mathcal{H}_r] = \mathrm{hammingExpectedReadsFormula}\,2\,r$. -/
theorem expectedReadsCode_binaryHammingCode {r : ℕ} (hr : 1 ≤ r) :
    expectedReadsCode (TauCeti.binaryHammingCode r) = hammingExpectedReadsFormula 2 r := by
  have _ : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
  have hmono : TauCeti.IsMonomialEquivalent
      (TauCeti.projectiveHammingCode (ZMod 2) (Fin r → ZMod 2)) (TauCeti.binaryHammingCode r) := by
    rw [TauCeti.binaryHammingCode_eq_reindex_projectiveHammingCode r]
    exact (TauCeti.isPermutationEquivalent_reindex _ _).symm.isMonomialEquivalent
  rw [expectedReadsCode_eq_hammingExpectedReadsFormula_of_isMonomialEquivalent (ZMod 2)
      (Fin r → ZMod 2) hmono,
    ZMod.card, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

end HammingCoverageDepth

end Papers.arxiv_2507_20639
