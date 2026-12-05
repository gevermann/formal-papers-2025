module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin D. Kim, Daniel Alabi, Lav R.
   Varshney, "Scalable Multiterminal Key Agreement via Error-Correcting Codes", arXiv:2512.18025
   (v1), https://arxiv.org/abs/2512.18025v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_18025.Defs
public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.TotalCorrelation
public import PaperLib.InformationTheory.Entropy.Polymatroid
public import PaperLib.InformationTheory.Entropy.SlepianWolf
public import PaperLib.InformationTheory.Coding.SingletonBound

/-!
# Partition KL Identity, Interactive SKA Converse, MDS Entropy, and Helper Bounds

This module formalizes Section 4 of `arXiv:2512.18025v1` (*Scalable Multiterminal Key Agreement
via Error-Correcting Codes*):

1. **Partition KL identity (Eq. (5))**: `partitionProdPMF`, `klDiv_partitionProdPMF_eq`, and
   the normalized partition divergence bound `partitionDivBound` with nonnegativity.
2. **Csiszár–Narayan interactive SKA converse (Eq. (4))**: multi-round transcript entropy
   accounting, local-randomness cancellation, Fano's inequality at active terminals,
   `isAchievableSKARate_le_partitionDivBound`, and `secretKeyCapacity_le_partitionDivBound`.
3. **MDS subset entropy (`main.tex:333`)**: `subsetEntropyReal_linearCodeSourcePMF_of_isMDS`
   establishing $H(Z_S) = \min(|S|, k) \log q$ via information sets and uniform fibers.
4. **Chan et al. MMI (Eq. (6)), Theorem 2 upper bound, and Proposition 1 (`main.tex:285–392`)**:
   `chanMMI`, `chanMMI_linearCodeSourcePMF_of_isMDS`, `secretKeyCapacity_le_of_isMDS`,
   `helperPartition`, and `prop1_helper_capacity_upper_bound`.

## Main declarations

* `Papers.arxiv_2512_18025.partitionProdPMF`,
  `Papers.arxiv_2512_18025.klDiv_partitionProdPMF_eq`,
  `Papers.arxiv_2512_18025.partitionDivBound`: partition product law and KL identity (Eq. (5)).
* `Papers.arxiv_2512_18025.isAchievableSKARate_le_partitionDivBound`,
  `Papers.arxiv_2512_18025.secretKeyCapacity_le_partitionDivBound`: interactive SKA partition
  converse (Eq. (4)).
* `Papers.arxiv_2512_18025.subsetEntropyReal_linearCodeSourcePMF_of_isMDS`: MDS subset entropy
  formula.
* `Papers.arxiv_2512_18025.chanMMI`,
  `Papers.arxiv_2512_18025.chanMMI_linearCodeSourcePMF_of_isMDS`,
  `Papers.arxiv_2512_18025.secretKeyCapacity_le_of_isMDS`: Chan et al. MMI (Eq. (6)) and
  Theorem 2 upper bound.
* `Papers.arxiv_2512_18025.helperPartition`,
  `Papers.arxiv_2512_18025.prop1_helper_capacity_upper_bound`: Proposition 1 helper-setting
  capacity upper bound.

## Source correspondence

* `main.tex` (`arXiv:2512.18025v1`):
  - Eq. (5) (`main.tex:318–326`): `partitionProdPMF`, `klDiv_partitionProdPMF_eq`,
    `partitionDivBound`, `partitionDivBound_nonneg`.
  - Eq. (4) (`main.tex:289–300`): `isAchievableSKARate_le_partitionDivBound`,
    `secretKeyCapacity_le_partitionDivBound`.
  - Subset entropy (`main.tex:333`): `subsetEntropyReal_linearCodeSourcePMF_of_isMDS`.
  - Eq. (6) & Theorem 2 upper bound (`main.tex:285–359`): `chanMMI`,
    `chanMMI_linearCodeSourcePMF_of_isMDS`, `secretKeyCapacity_le_of_isMDS`.
  - Proposition 1 (`main.tex:362–392`): `helperPartition`, `prop1_helper_capacity_upper_bound`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open Filter Topology MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2512_18025

/-! ### 1. Partition KL Divergence Identity and Divergence Bound (Eq. (5)) -/

section PartitionKL

/-- Coordinate-partition equivalence splitting `(∀ i : V, α i)` across parts `C ∈ part.parts`. -/
def partitionProdEquiv {V : Type*} [Fintype V] [DecidableEq V] {α : V → Type*}
    (part : Finpartition (Finset.univ : Finset V)) :
    (∀ i : V, α i) ≃ (∀ C : part.parts, ∀ i : C.1, α i.1) where
  toFun x C i := x i.1
  invFun y i :=
    y ⟨part.part i, part.part_mem.2 (Finset.mem_univ i)⟩
      ⟨i, part.mem_part (Finset.mem_univ i)⟩
  left_inv _ := rfl
  right_inv y := by
    funext ⟨C, hC⟩ ⟨i, hi⟩
    dsimp only
    have hdep : ∀ (C₁ C₂ : Finset V) (h₁ : C₁ ∈ part.parts) (h₂ : C₂ ∈ part.parts)
        (_ : C₁ = C₂) (hi₁ : i ∈ C₁) (hi₂ : i ∈ C₂),
        y ⟨C₁, h₁⟩ ⟨i, hi₁⟩ = y ⟨C₂, h₂⟩ ⟨i, hi₂⟩ := by
      rintro _ _ _ _ rfl _ _; rfl
    exact hdep (part.part i) C _ hC (part.part_eq_of_mem hC hi) _ hi

private lemma klDiv_map_measurableEquiv' {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

/-- Product distribution $\prod_{C \in \mathcal{P}} P_{Z_C}$ induced by a finite partition
`part` of `Finset.univ : Finset V` from the joint distribution `P` (Eq. (5)). -/
def partitionProdPMF {V : Type*} [Fintype V] [DecidableEq V] {α : V → Type*}
    [∀ i, Fintype (α i)] (P : PMF (∀ i : V, α i))
    (part : Finpartition (Finset.univ : Finset V)) : PMF (∀ i : V, α i) :=
  (ProbabilityTheory.prodPMF fun C : part.parts ↦ P.map C.1.restrict).map
    (partitionProdEquiv part).symm

/-- Definitional unfolding of `partitionProdPMF`. -/
theorem partitionProdPMF_def {V : Type*} [Fintype V] [DecidableEq V] {α : V → Type*}
    [∀ i, Fintype (α i)] (P : PMF (∀ i : V, α i))
    (part : Finpartition (Finset.univ : Finset V)) :
    partitionProdPMF P part =
      (ProbabilityTheory.prodPMF fun C : part.parts ↦ P.map C.1.restrict).map
        (partitionProdEquiv part).symm := by
  rfl

/-- Pointwise evaluation formula for `partitionProdPMF`. -/
@[simp, grind =]
theorem partitionProdPMF_apply {V : Type*} [Fintype V] [DecidableEq V] {α : V → Type*}
    [∀ i, Fintype (α i)] (P : PMF (∀ i : V, α i))
    (part : Finpartition (Finset.univ : Finset V)) (x : ∀ i : V, α i) :
    partitionProdPMF P part x = ∏ C ∈ part.parts, P.map C.restrict (C.restrict x) := by
  classical
  set e := partitionProdEquiv (α := α) part
  rw [partitionProdPMF_def, PMF.map_apply, tsum_eq_single (e x)]
  · split_ifs with h
    · rw [ProbabilityTheory.prodPMF_apply,
        ← Finset.prod_coe_sort part.parts (fun C ↦ P.map C.restrict (C.restrict x))]; rfl
    · exact False.elim (h (e.symm_apply_apply x).symm)
  · intro a ha
    split_ifs with h
    · exact False.elim (ha (by rw [h, e.apply_symm_apply]))
    · rfl

/-- **Partition KL divergence identity** (Eq. (5), `main.tex:318–326`):
$D(P_{Z_V} \Vert \prod_{C \in \mathcal{P}} P_{Z_C}) = \sum_{C \in \mathcal{P}} H(Z_C) - H(Z_V)$. -/
theorem klDiv_partitionProdPMF_eq {V : Type*} [Fintype V] [DecidableEq V] {α : V → Type*}
    [∀ i, Fintype (α i)] (P : PMF (∀ i : V, α i))
    (part : Finpartition (Finset.univ : Finset V)) :
    let _ : ∀ i, MeasurableSpace (α i) := fun _ ↦ ⊤
    (klDiv P.toMeasure (partitionProdPMF P part).toMeasure).toReal =
      (∑ C ∈ part.parts, subsetEntropyReal P.toMeasure C) -
        subsetEntropyReal P.toMeasure Finset.univ := by
  intro _
  have _ : ∀ i, MeasurableSingletonClass (α i) := fun _ ↦ ⟨fun _ ↦ trivial⟩
  let e := partitionProdEquiv (α := α) part
  let em : (∀ i : V, α i) ≃ᵐ (∀ C : part.parts, ∀ i : C.1, α i.1) :=
    ⟨e, Measurable.of_discrete, Measurable.of_discrete⟩
  let Q : PMF (∀ C : part.parts, ∀ i : C.1, α i.1) := P.map e
  have hQ_marg : ∀ C : part.parts, Q.map (fun y ↦ y C) = P.map C.1.restrict := fun C ↦ by
    dsimp only [Q]; rw [PMF.map_comp]; rfl
  have hQ_meas : Q.toMeasure = P.toMeasure.map em := (PMF.toMeasure_map e P em.measurable).symm
  have hprod_meas :
      (ProbabilityTheory.prodPMF fun C : part.parts ↦ Q.map (fun y ↦ y C)).toMeasure =
        (partitionProdPMF P part).toMeasure.map em := by
    have hprod_eq : ProbabilityTheory.prodPMF (fun C : part.parts ↦ Q.map (fun y ↦ y C)) =
        (partitionProdPMF P part).map e := by
      rw [partitionProdPMF_def, PMF.map_comp, show (⇑e ∘ ⇑e.symm) = id from
          funext e.apply_symm_apply, PMF.map_id]
      exact congrArg ProbabilityTheory.prodPMF (funext hQ_marg)
    exact hprod_eq ▸ (PMF.toMeasure_map e (partitionProdPMF P part) em.measurable).symm
  have hkl_eq : klDiv P.toMeasure (partitionProdPMF P part).toMeasure =
      klDiv Q.toMeasure
        (ProbabilityTheory.prodPMF fun C : part.parts ↦ Q.map (fun y ↦ y C)).toMeasure := by
    rw [← klDiv_map_measurableEquiv' P.toMeasure (partitionProdPMF P part).toMeasure em,
      hQ_meas, hprod_meas]
  have htc := toReal_klDiv_prodPMF_eval_eq_pmfTotalCorrelationReal Q
  rw [pmfTotalCorrelationReal_def, totalCorrelationReal_def] at htc
  rw [hkl_eq, htc]
  have hsum_parts : (∑ C : part.parts, shannonEntropyReal (Q.toMeasure.map (fun y ↦ y C))) =
      ∑ C ∈ part.parts, subsetEntropyReal P.toMeasure C := by
    rw [← Finset.sum_coe_sort part.parts (fun C ↦ subsetEntropyReal P.toMeasure C)]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    rw [subsetEntropyReal_eq_shannonEntropyReal, hQ_meas,
      Measure.map_map (measurable_pi_apply C) em.measurable]
    have hcomp : ((fun y : ∀ D : part.parts, ∀ i : D.1, α i.1 ↦ y C) ∘ ⇑em) = C.1.restrict :=
      rfl
    rw [hcomp]
  have huniv : subsetEntropyReal Q.toMeasure Finset.univ =
      subsetEntropyReal P.toMeasure Finset.univ := by
    rw [subsetEntropyReal_univ, subsetEntropyReal_univ, hQ_meas, shannonEntropyReal_map_equiv]
  rw [hsum_parts, huniv]

/-- Normalized partition divergence bound
$\frac{1}{|\mathcal{P}| - 1}\left(\sum_{C \in \mathcal{P}} H(Z_C) - H(Z_V)\right)$ appearing in
Eqs. (4)–(5). -/
def partitionDivBound {V : Type*} [Fintype V] [DecidableEq V] {α : V → Type*}
    [∀ i, Fintype (α i)] (P : PMF (∀ i : V, α i))
    (part : Finpartition (Finset.univ : Finset V)) : ℝ :=
  let _ : ∀ i, MeasurableSpace (α i) := fun _ ↦ ⊤
  ((part.parts.card : ℝ) - 1)⁻¹ *
    ((∑ C ∈ part.parts, subsetEntropyReal P.toMeasure C) -
      subsetEntropyReal P.toMeasure Finset.univ)

/-- Definitional unfolding of `partitionDivBound`. -/
theorem partitionDivBound_def {V : Type*} [Fintype V] [DecidableEq V] {α : V → Type*}
    [∀ i, Fintype (α i)] (P : PMF (∀ i : V, α i))
    (part : Finpartition (Finset.univ : Finset V)) :
    partitionDivBound P part =
      let _ : ∀ i, MeasurableSpace (α i) := fun _ ↦ ⊤
      ((part.parts.card : ℝ) - 1)⁻¹ *
        ((∑ C ∈ part.parts, subsetEntropyReal P.toMeasure C) -
          subsetEntropyReal P.toMeasure Finset.univ) := by
  rfl

/-- Nonnegativity of `partitionDivBound` whenever `2 ≤ part.parts.card`. -/
theorem partitionDivBound_nonneg {V : Type*} [Fintype V] [DecidableEq V] {α : V → Type*}
    [∀ i, Fintype (α i)] (P : PMF (∀ i : V, α i))
    {part : Finpartition (Finset.univ : Finset V)} (hpart : 2 ≤ part.parts.card) :
    0 ≤ partitionDivBound P part := by
  rw [partitionDivBound_def]; dsimp only
  rw [← klDiv_partitionProdPMF_eq P part]
  have hden : 0 < (part.parts.card : ℝ) - 1 := by
    have : (2 : ℝ) ≤ part.parts.card := by exact_mod_cast hpart
    linarith
  exact mul_nonneg (inv_nonneg.mpr hden.le) ENNReal.toReal_nonneg

end PartitionKL

/-! ### 2. Interactive SKA Partition Converse (Eq. (4)) -/

section PartitionConverse

private lemma measurable_of_finite' {X Y : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] (f : X → Y) : Measurable f :=
  fun s _ ↦ (Set.toFinite (f ⁻¹' s)).measurableSet

private lemma pmf_bind_prod_toMeasure {A B : Type*} [Finite A] [Finite B]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B]
    (pA : PMF A) (pB : PMF B) :
    (pA.bind fun a ↦ pB.map (Prod.mk a)).toMeasure = pA.toMeasure.prod pB.toMeasure := by
  classical
  rw [Measure.ext_iff_singleton]; rintro ⟨a, b⟩
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    ← Set.singleton_prod_singleton, Measure.prod_prod,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.bind_apply, tsum_eq_single a]
  · rw [PMF.map_apply, tsum_eq_single b]
    · simp
    · intro b' hb'; split_ifs with h <;> [exact False.elim (hb' (congrArg Prod.snd h).symm); rfl]
  · intro a' ha'
    have hzero : pB.map (Prod.mk a') (a, b) = 0 := by
      rw [PMF.map_apply, tsum_eq_zero_iff]; intro b'
      split_ifs with h <;> [exact False.elim (ha' (congrArg Prod.fst h).symm); rfl]
    rw [hzero, mul_zero]

private lemma pi_const_map_restrict {V : Type*} [Finite V] {α : V → Type*}
    [∀ i, Finite (α i)] (P : PMF (∀ i : V, α i)) (m : ℕ) (S : Finset V) :
    (PMF.pi fun _ : Fin m ↦ P).map (fun z k (i : S) ↦ z k i.1) =
      PMF.pi fun _ : Fin m ↦ P.map S.restrict := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : ∀ i, Fintype (α i) := fun i ↦ Fintype.ofFinite (α i)
  ext zS
  rw [PMF.map_apply, PMF.pi_apply, tsum_fintype]
  simp_rw [PMF.map_apply, tsum_fintype, Fintype.prod_sum, PMF.pi_apply]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hz : zS = fun k (i : S) ↦ z k i.1
  · subst hz; split_ifs with h
    · refine Finset.prod_congr rfl fun k _ ↦ ?_
      split_ifs with h' <;> [rfl; exact False.elim (h' rfl)]
    · exact False.elim (h rfl)
  · split_ifs with h
    · exact False.elim (hz h)
    · have hex : ∃ k : Fin m, zS k ≠ S.restrict (z k) := by
        by_contra hnot; push Not at hnot; exact hz (funext fun k ↦ hnot k)
      obtain ⟨k, hk⟩ := hex
      refine (Finset.prod_eq_zero (Finset.mem_univ k) ?_).symm
      split_ifs with h' <;> [exact False.elim (hk h'); rfl]

private lemma pi_map_restrict_finset {V : Type*} [Fintype V] {β : V → Type*}
    [∀ i, Finite (β i)] (q : ∀ i : V, PMF (β i)) (S : Finset V) :
    (PMF.pi q).map (fun u (i : S) ↦ u i.1) = PMF.pi fun i : S ↦ q i.1 := by
  classical
  let _ : ∀ i, Fintype (β i) := fun i ↦ Fintype.ofFinite (β i)
  let T : Finset V := Finset.univ \ S
  let eU : (∀ i : V, β i) ≃ (∀ i : S, β i.1) × (∀ i : T, β i.1) :=
    { toFun u := (fun i ↦ u i.1, fun i ↦ u i.1)
      invFun p i := if hi : i ∈ S then p.1 ⟨i, hi⟩
        else p.2 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩
      left_inv u := funext fun i ↦ by by_cases hi : i ∈ S <;> simp [hi]
      right_inv p := Prod.ext (funext fun ⟨i, hi⟩ ↦ by simp [hi])
        (funext fun ⟨i, hi⟩ ↦ by simp [(Finset.mem_sdiff.mp hi).2]) }
  have hfst : ∀ (uS' : ∀ i : S, β i.1) (uC : ∀ i : T, β i.1),
      (fun i : S ↦ eU.symm (uS', uC) i.1) = uS' := fun uS' uC ↦ by
    funext ⟨i, hi⟩; simp [eU, hi]
  have hpi : ∀ (uS' : ∀ i : S, β i.1) (uC : ∀ i : T, β i.1),
      PMF.pi q (eU.symm (uS', uC)) = (∏ i : S, q i.1 (uS' i)) * ∏ i : T, q i.1 (uC i) := by
    intro uS' uC
    rw [PMF.pi_apply, ← Finset.prod_sdiff (Finset.subset_univ S), mul_comm,
      ← Finset.prod_coe_sort S (fun i ↦ q i (eU.symm (uS', uC) i)),
      ← Finset.prod_coe_sort T (fun i ↦ q i (eU.symm (uS', uC) i))]
    congr 1
    · exact Finset.prod_congr rfl fun ⟨i, hi⟩ _ ↦ by simp [eU, hi]
    · exact Finset.prod_congr rfl fun ⟨i, hi⟩ _ ↦ by simp [eU, (Finset.mem_sdiff.mp hi).2]
  ext uS
  rw [PMF.map_apply, PMF.pi_apply, tsum_fintype,
    ← Fintype.sum_equiv eU.symm _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
  simp_rw [hfst, hpi]
  rw [Finset.sum_eq_single uS]
  · simp only [↓reduceIte, ← Finset.mul_sum]
    have hcomp : (∑ uC : ∀ i : T, β i.1, ∏ i : T, q i.1 (uC i)) = 1 := by
      rw [← Fintype.prod_sum]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      rw [← (q i.1).tsum_coe, tsum_fintype]
    rw [hcomp, mul_one]
  · intro uS' _ huS'
    exact Finset.sum_eq_zero fun _ _ ↦ by simp [huS'.symm]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ uS))

private abbrev OmegaSpace {V : Type*} (α : V → Type*) (uCard : V → ℕ) (m : ℕ) :=
  (Fin m → ∀ i : V, α i) × (∀ i : V, Fin (uCard i))

private abbrev ViewSpace {V : Type*} (α : V → Type*) (uCard : V → ℕ) (m : ℕ) (S : Finset V) :=
  (Fin m → ∀ i : S, α i.1) × (∀ i : S, Fin (uCard i.1))

private def viewRV {V : Type*} [Fintype V] {α : V → Type*} [∀ i, Fintype (α i)] {m : ℕ}
    (proto : SKAProtocol V α m) (S : Finset V) (ω : OmegaSpace α proto.uCard m) :
    ViewSpace α proto.uCard m S :=
  (fun k i ↦ ω.1 k i.1, fun i ↦ ω.2 i.1)

private lemma shannonEntropyRVReal_viewRV {V : Type*} [Fintype V] [DecidableEq V]
    {α : V → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] {m : ℕ} (P : PMF (∀ i : V, α i))
    (proto : SKAProtocol V α m) (S : Finset V) :
    shannonEntropyRVReal (viewRV proto S) (proto.samplePMF P).toMeasure =
      (m : ℝ) * subsetEntropyReal P.toMeasure S +
        ∑ i ∈ S, pmfShannonEntropyReal (proto.randPMF i) := by
  let _ : MeasurableSingletonClass (OmegaSpace α proto.uCard m) := inferInstance
  let pZ : PMF (Fin m → ∀ i : S, α i.1) := PMF.pi fun _ : Fin m ↦ P.map S.restrict
  let pU : PMF (∀ i : S, Fin (proto.uCard i.1)) := PMF.pi fun i : S ↦ proto.randPMF i.1
  have hmap_pmf :
      (proto.samplePMF P).map (viewRV proto S) = pZ.bind fun zS ↦ pU.map (Prod.mk zS) := by
    rw [SKAProtocol.samplePMF_def, PMF.map_bind]
    have hcomp :
        (fun z : Fin m → ∀ i : V, α i ↦
          ((PMF.pi proto.randPMF).map fun u ↦ (z, u)).map (viewRV proto S)) =
        (fun zS : Fin m → ∀ i : S, α i.1 ↦ pU.map (Prod.mk zS)) ∘
          (fun z (k : Fin m) (i : S) ↦ z k i.1) := by
      funext z
      rw [PMF.map_comp]
      change (PMF.pi proto.randPMF).map
          ((Prod.mk (fun k (i : S) ↦ z k i.1)) ∘ (fun u (i : S) ↦ u i.1)) = _
      rw [← PMF.map_comp, pi_map_restrict_finset proto.randPMF S]
      rfl
    rw [hcomp, ← PMF.bind_map, pi_const_map_restrict P m S]
  rw [shannonEntropyRVReal_def, PMF.toMeasure_map _ _ (measurable_of_finite' _), hmap_pmf,
    pmf_bind_prod_toMeasure, shannonEntropyReal_eq_snd_add_condEntropyReal,
    Measure.snd_prod, condEntropyReal_prod, shannonEntropyReal_toMeasure,
    shannonEntropyReal_toMeasure, pmfShannonEntropyReal_pi_const, pmfShannonEntropyReal_pi,
    Finset.sum_coe_sort S (fun i ↦ pmfShannonEntropyReal (proto.randPMF i)), add_comm]
  rw [subsetEntropyReal_eq_shannonEntropyReal, PMF.toMeasure_map _ _ (measurable_of_finite' _),
    shannonEntropyReal_toMeasure]

private lemma condEntropyRVReal_prod_left_le {Ω X Y Z : Type*} [MeasurableSpace Ω]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    condEntropyRVReal U (fun ω ↦ (V ω, W ω)) P ≤ condEntropyRVReal U V P := by
  have h : (Prod.fst ∘ fun ω ↦ (V ω, W ω)) = V := rfl
  simpa only [h] using condEntropyRVReal_le_comp_right hU (hV.prodMk hW) measurable_fst

private lemma condEntropyRVReal_prefixTranscript_le {V : Type*} [Fintype V] [DecidableEq V]
    {α : V → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] {m : ℕ} (P : PMF (∀ i : V, α i))
    (proto : SKAProtocol V α m) (part : Finpartition (Finset.univ : Finset V)) :
    ∀ t : ℕ, ∀ ht : t ≤ proto.rounds,
      ∑ C ∈ part.parts,
          condEntropyRVReal
            (fun ω (s : Fin t) ↦ proto.roundMsg ω.1 ω.2 s.val (s.isLt.trans_le ht))
            (viewRV proto C) (proto.samplePMF P).toMeasure ≤
        ((part.parts.card : ℝ) - 1) *
          shannonEntropyRVReal
            (fun ω (s : Fin t) ↦ proto.roundMsg ω.1 ω.2 s.val (s.isLt.trans_le ht))
            (proto.samplePMF P).toMeasure := by
  let μ := (proto.samplePMF P).toMeasure
  intro t
  induction t with
  | zero =>
    intro ht
    let c₀ : ∀ s : Fin 0, Fin (proto.msgCard ⟨s.val, s.isLt.trans_le ht⟩) :=
      fun s ↦ Fin.elim0 s
    have hconst :
        (fun (ω : OmegaSpace α proto.uCard m) (s : Fin 0) ↦
            proto.roundMsg ω.1 ω.2 s.val (s.isLt.trans_le ht)) =
          fun _ ↦ c₀ := by
      funext _ s
      exact Fin.elim0 s
    rw [hconst, shannonEntropyRVReal_const, mul_zero]
    refine Finset.sum_nonpos fun C _ ↦ ?_
    exact le_of_eq (condEntropyRVReal_const_left _ (measurable_of_finite' _).aemeasurable)
  | succ t ih =>
    intro ht1
    have ht : t ≤ proto.rounds := Nat.le_of_lt ht1
    let T₁ : OmegaSpace α proto.uCard m →
        ∀ s : Fin (t + 1), Fin (proto.msgCard ⟨s.val, s.isLt.trans_le ht1⟩) :=
      fun ω s ↦ proto.roundMsg ω.1 ω.2 s.val (s.isLt.trans_le ht1)
    let T₀ : OmegaSpace α proto.uCard m →
        ∀ s : Fin t, Fin (proto.msgCard ⟨s.val, s.isLt.trans_le ht⟩) :=
      fun ω s ↦ proto.roundMsg ω.1 ω.2 s.val (s.isLt.trans_le ht)
    let Mt : OmegaSpace α proto.uCard m → Fin (proto.msgCard ⟨t, ht1⟩) :=
      fun ω ↦ proto.roundMsg ω.1 ω.2 t ht1
    let β := fun s : Fin (t + 1) ↦ Fin (proto.msgCard ⟨s.val, s.isLt.trans_le ht1⟩)
    let e : (∀ s : Fin (t + 1), β s) ≃ᵐ
        (Fin (proto.msgCard ⟨t, ht1⟩) ×
          ∀ s : Fin t, Fin (proto.msgCard ⟨s.val, s.isLt.trans_le ht⟩)) :=
      ⟨(Fin.snocEquiv β).symm, measurable_of_finite' _, measurable_of_finite' _⟩
    have he_comp : (⇑e ∘ T₁) = fun ω ↦ (Mt ω, T₀ ω) := rfl
    have hT₁_ent : shannonEntropyRVReal T₁ μ =
        shannonEntropyRVReal T₀ μ + condEntropyRVReal Mt T₀ μ := by
      rw [← shannonEntropyRVReal_comp_equiv e (measurable_of_finite' T₁).aemeasurable, he_comp,
        shannonEntropyRVReal_prod_eq_right (measurable_of_finite' Mt).aemeasurable
          (measurable_of_finite' T₀).aemeasurable]
    have hC_step : ∀ C ∈ part.parts, condEntropyRVReal T₁ (viewRV proto C) μ =
        condEntropyRVReal T₀ (viewRV proto C) μ +
          condEntropyRVReal Mt (fun ω ↦ (T₀ ω, viewRV proto C ω)) μ := fun C _ ↦ by
      rw [← condEntropyRVReal_comp_equiv_left e (measurable_of_finite' T₁).aemeasurable
          (measurable_of_finite' _).aemeasurable, he_comp,
        condEntropyRVReal_prod_left (measurable_of_finite' Mt).aemeasurable
          (measurable_of_finite' T₀).aemeasurable (measurable_of_finite' _).aemeasurable]
    let i₀ : V := proto.speaker ⟨t, ht1⟩
    let C₀ : Finset V := part.part i₀
    have hC₀_mem : C₀ ∈ part.parts := part.part_mem.2 (Finset.mem_univ i₀)
    have hi₀_mem : i₀ ∈ C₀ := part.mem_part (Finset.mem_univ i₀)
    have hMt_det : condEntropyRVReal Mt (fun ω ↦ (T₀ ω, viewRV proto C₀ ω)) μ = 0 := by
      let g : ((∀ s : Fin t, Fin (proto.msgCard ⟨s.val, s.isLt.trans_le ht⟩)) ×
            ViewSpace α proto.uCard m C₀) → Fin (proto.msgCard ⟨t, ht1⟩) :=
        fun p ↦ proto.msgFn ⟨t, ht1⟩ (fun k ↦ p.2.1 k ⟨i₀, hi₀_mem⟩) (p.2.2 ⟨i₀, hi₀_mem⟩)
          (fun s ↦ p.1 ⟨s.val, s.isLt⟩)
      have hg : Mt = g ∘ (fun ω ↦ (T₀ ω, viewRV proto C₀ ω)) :=
        funext fun ω ↦ proto.roundMsg_eq ω.1 ω.2 t ht1
      exact hg ▸ condEntropyRVReal_comp_self (measurable_of_finite' g)
        (measurable_of_finite' _).aemeasurable
    have hsum_Mt : ∑ C ∈ part.parts, condEntropyRVReal Mt (fun ω ↦ (T₀ ω, viewRV proto C ω)) μ ≤
        ((part.parts.card : ℝ) - 1) * condEntropyRVReal Mt T₀ μ := by
      rw [← Finset.add_sum_erase part.parts _ hC₀_mem, hMt_det, zero_add]
      refine (Finset.sum_le_sum fun C _ ↦ condEntropyRVReal_prod_left_le
        (measurable_of_finite' Mt).aemeasurable (measurable_of_finite' T₀).aemeasurable
        (measurable_of_finite' (viewRV proto C)).aemeasurable).trans_eq ?_
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hC₀_mem,
        Nat.cast_sub (Finset.card_pos.mpr ⟨C₀, hC₀_mem⟩), Nat.cast_one]
    have hsum_eq : ∑ C ∈ part.parts, condEntropyRVReal T₁ (viewRV proto C) μ =
        (∑ C ∈ part.parts, condEntropyRVReal T₀ (viewRV proto C) μ) +
          ∑ C ∈ part.parts, condEntropyRVReal Mt (fun ω ↦ (T₀ ω, viewRV proto C ω)) μ := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl hC_step
    change ∑ C ∈ part.parts, condEntropyRVReal T₁ (viewRV proto C) μ ≤
      ((part.parts.card : ℝ) - 1) * shannonEntropyRVReal T₁ μ
    rw [hsum_eq, hT₁_ent, mul_add]
    exact add_le_add (ih ht) hsum_Mt

private lemma condEntropyRVReal_pi_fin_le_sum {Ω γ : Type*} [MeasurableSpace Ω]
    [Fintype γ] [MeasurableSpace γ] [MeasurableSingletonClass γ] {P : Measure Ω}
    [IsProbabilityMeasure P] :
    ∀ (d : ℕ) {β : Fin d → Type*} [∀ k, Fintype (β k)] [∀ k, MeasurableSpace (β k)]
      [∀ k, MeasurableSingletonClass (β k)] (Y : ∀ k : Fin d, Ω → β k) {W : Ω → γ},
      (∀ k, AEMeasurable (Y k) P) → AEMeasurable W P →
        condEntropyRVReal (fun ω k ↦ Y k ω) W P ≤ ∑ k : Fin d, condEntropyRVReal (Y k) W P := by
  intro d
  induction d with
  | zero =>
    intro β _ _ _ Y W _ hW
    have hc : (fun ω (k : Fin 0) ↦ Y k ω) = fun _ k ↦ Fin.elim0 k :=
      funext fun _ ↦ funext fun k ↦ Fin.elim0 k
    rw [hc, Finset.univ_eq_empty, Finset.sum_empty, condEntropyRVReal_const_left _ hW]
  | succ d ih =>
    intro β _ _ _ Y W hY hW
    let e : (∀ k : Fin (d + 1), β k) ≃ᵐ β (Fin.last d) × (∀ j : Fin d, β j.castSucc) :=
      ⟨(Fin.snocEquiv β).symm, measurable_of_finite' _, measurable_of_finite' _⟩
    have he : (⇑e ∘ fun ω k ↦ Y k ω) =
        fun ω ↦ (Y (Fin.last d) ω, fun j : Fin d ↦ Y j.castSucc ω) := rfl
    rw [← condEntropyRVReal_comp_equiv_left e (AEMeasurable.of_eval hY) hW, he,
      condEntropyRVReal_prod_left (hY (Fin.last d))
        (AEMeasurable.of_eval fun j : Fin d ↦ hY j.castSucc) hW,
      Fin.sum_univ_castSucc]
    have htail := ih (fun j : Fin d ↦ Y j.castSucc) (fun j : Fin d ↦ hY j.castSucc) hW
    have hhead := condEntropyRVReal_prod_right_le (hY (Fin.last d))
      (AEMeasurable.of_eval fun j : Fin d ↦ hY j.castSucc) hW
    linarith only [htail, hhead]

private lemma condEntropyRVReal_viewUniv_le_sum_parts {V : Type*} [Fintype V] [DecidableEq V]
    {α : V → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] {m : ℕ} {P : PMF (∀ i : V, α i)}
    (proto : SKAProtocol V α m) (part : Finpartition (Finset.univ : Finset V))
    {γ : Type*} [Fintype γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (W : OmegaSpace α proto.uCard m → γ) :
    let μ := (proto.samplePMF P).toMeasure
    condEntropyRVReal (viewRV proto Finset.univ) W μ ≤
      ∑ C ∈ part.parts, condEntropyRVReal (viewRV proto C) W μ := by
  intro μ
  let e : ViewSpace α proto.uCard m Finset.univ ≃ᵐ
      (∀ C : part.parts, ViewSpace α proto.uCard m C.1) :=
    { toFun v C := (fun k i ↦ v.1 k ⟨i.1, Finset.mem_univ _⟩, fun i ↦ v.2 ⟨i.1, Finset.mem_univ _⟩)
      invFun w :=
        (fun k i ↦ (w ⟨part.part i.1, part.part_mem.2 (Finset.mem_univ i.1)⟩).1 k
            ⟨i.1, part.mem_part (Finset.mem_univ i.1)⟩,
          fun i ↦ (w ⟨part.part i.1, part.part_mem.2 (Finset.mem_univ i.1)⟩).2
            ⟨i.1, part.mem_part (Finset.mem_univ i.1)⟩)
      left_inv v := Prod.ext (funext fun _ ↦ funext fun _ ↦ rfl) (funext fun _ ↦ rfl)
      right_inv w := funext fun ⟨C, hC⟩ ↦ by
        ext1
        · funext k ⟨i, hi⟩
          dsimp only
          have hdep : ∀ (C₁ C₂ : Finset V) (h₁ : C₁ ∈ part.parts) (h₂ : C₂ ∈ part.parts)
              (_ : C₁ = C₂) (hi₁ : i ∈ C₁) (hi₂ : i ∈ C₂),
              (w ⟨C₁, h₁⟩).1 k ⟨i, hi₁⟩ = (w ⟨C₂, h₂⟩).1 k ⟨i, hi₂⟩ := by
            rintro _ _ _ _ rfl _ _; rfl
          exact hdep (part.part i) C _ hC (part.part_eq_of_mem hC hi) _ hi
        · funext ⟨i, hi⟩
          dsimp only
          have hdep : ∀ (C₁ C₂ : Finset V) (h₁ : C₁ ∈ part.parts) (h₂ : C₂ ∈ part.parts)
              (_ : C₁ = C₂) (hi₁ : i ∈ C₁) (hi₂ : i ∈ C₂),
              (w ⟨C₁, h₁⟩).2 ⟨i, hi₁⟩ = (w ⟨C₂, h₂⟩).2 ⟨i, hi₂⟩ := by
            rintro _ _ _ _ rfl _ _; rfl
          exact hdep (part.part i) C _ hC (part.part_eq_of_mem hC hi) _ hi
      measurable_toFun := measurable_of_finite' _
      measurable_invFun := measurable_of_finite' _ }
  let d := Fintype.card part.parts
  let ed : Fin d ≃ part.parts := (Fintype.equivFin part.parts).symm
  let eFin : (∀ C : part.parts, ViewSpace α proto.uCard m C.1) ≃ᵐ
      (∀ k : Fin d, ViewSpace α proto.uCard m (ed k).1) :=
    ⟨(Equiv.piCongrLeft (fun C ↦ ViewSpace α proto.uCard m C.1) ed).symm,
      measurable_of_finite' _, measurable_of_finite' _⟩
  let eTot := e.trans eFin
  have hcomp :
      (⇑eTot ∘ viewRV proto Finset.univ) = fun ω k ↦ viewRV proto (ed k).1 ω := rfl
  rw [← condEntropyRVReal_comp_equiv_left eTot (measurable_of_finite' _).aemeasurable
      (measurable_of_finite' W).aemeasurable, hcomp]
  refine (condEntropyRVReal_pi_fin_le_sum d (fun k ω ↦ viewRV proto (ed k).1 ω)
    (fun k ↦ (measurable_of_finite' _).aemeasurable)
    (measurable_of_finite' W).aemeasurable).trans_eq ?_
  rw [← Finset.sum_coe_sort part.parts (fun C ↦ condEntropyRVReal (viewRV proto C) W μ)]
  exact ed.sum_comp fun C ↦ condEntropyRVReal (viewRV proto C) W μ

private lemma condEntropyRVReal_key_le_fano {V : Type*} [Fintype V] [DecidableEq V]
    {α : V → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] {m : ℕ} (P : PMF (∀ i : V, α i))
    (proto : SKAProtocol V α m) {C : Finset V} {i₀ : V} (hi₀ : i₀ ∈ C) :
    let μ := (proto.samplePMF P).toMeasure
    condEntropyRVReal (fun ω ↦ proto.keyFn ω.1 ω.2)
        (fun ω ↦ (viewRV proto C ω, proto.transcript ω.1 ω.2)) μ ≤
      Real.log 2 + proto.recoverErrorProb P i₀ * Real.log (proto.keyCard : ℝ) := by
  intro μ
  have hkpos : 0 < proto.keyCard := proto.keyCard_pos P
  by_cases hk2 : 2 ≤ proto.keyCard
  · let gHat : (ViewSpace α proto.uCard m C ×
        ∀ t : Fin proto.rounds, Fin (proto.msgCard t)) → Fin proto.keyCard :=
      fun p ↦ proto.dec i₀ (fun k ↦ p.1.1 k ⟨i₀, hi₀⟩) (p.1.2 ⟨i₀, hi₀⟩) p.2
    have hfano := condEntropyRVReal_le_binEntropy_add_mul_log (P := μ)
      (by simpa using hk2 : 2 ≤ Fintype.card (Fin proto.keyCard))
      (measurable_of_finite' (fun ω ↦ proto.keyFn ω.1 ω.2)).aemeasurable
      (measurable_of_finite'
        (fun ω ↦ (viewRV proto C ω, proto.transcript ω.1 ω.2))).aemeasurable
      (measurable_of_finite' gHat)
    have herr : μ.real {ω | gHat (viewRV proto C ω, proto.transcript ω.1 ω.2) ≠
        proto.keyFn ω.1 ω.2} = proto.recoverErrorProb P i₀ := by
      rw [proto.recoverErrorProb_eq_sum]
      have hs : {ω : OmegaSpace α proto.uCard m |
            gHat (viewRV proto C ω, proto.transcript ω.1 ω.2) ≠ proto.keyFn ω.1 ω.2} =
          ((Finset.univ.filter fun ω : OmegaSpace α proto.uCard m ↦
            gHat (viewRV proto C ω, proto.transcript ω.1 ω.2) ≠ proto.keyFn ω.1 ω.2 :
            Finset _) : Set _) := by ext ω; simp
      rw [Measure.real, hs, ← sum_measure_singleton,
        ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _, Finset.sum_filter]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      by_cases h : gHat (viewRV proto C ω, proto.transcript ω.1 ω.2) ≠ proto.keyFn ω.1 ω.2
      · have h' : proto.keyFn ω.1 ω.2 ≠ proto.dec i₀ (fun k ↦ ω.1 k i₀) (ω.2 i₀)
            (proto.transcript ω.1 ω.2) := h.symm
        simp [h, h', μ, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      · have h' : ¬(proto.keyFn ω.1 ω.2 ≠ proto.dec i₀ (fun k ↦ ω.1 k i₀) (ω.2 i₀)
            (proto.transcript ω.1 ω.2)) := fun hc ↦ h hc.symm
        simp [h, h']
    rw [herr, Fintype.card_fin] at hfano
    have herr_nn : 0 ≤ proto.recoverErrorProb P i₀ := herr ▸ measureReal_nonneg
    have hlog_le : Real.log ((proto.keyCard : ℝ) - 1) ≤ Real.log (proto.keyCard : ℝ) := by
      have hk_real : (2 : ℝ) ≤ proto.keyCard := by exact_mod_cast hk2
      exact Real.log_le_log (by linarith) (by linarith)
    exact hfano.trans (add_le_add Real.binEntropy_le_log_two
      (mul_le_mul_of_nonneg_left hlog_le herr_nn))
  · have hk1 : proto.keyCard = 1 := by omega
    have : Unique (Fin proto.keyCard) := by rw [hk1]; infer_instance
    rw [show (fun ω : OmegaSpace α proto.uCard m ↦ proto.keyFn ω.1 ω.2) = fun _ ↦ default from
        funext fun _ ↦ Subsingleton.elim _ _,
      condEntropyRVReal_const_left _ (measurable_of_finite' _).aemeasurable]
    have herr_nn : 0 ≤ proto.recoverErrorProb P i₀ := by
      rw [proto.recoverErrorProb_eq_sum]
      exact Finset.sum_nonneg fun _ _ ↦ by
        split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
    rw [hk1, Nat.cast_one, Real.log_one, mul_zero, add_zero]
    exact Real.log_nonneg (by norm_num)

private lemma condEntropyRVReal_key_transcript_eq {V : Type*} [Fintype V]
    {α : V → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] {m : ℕ} (P : PMF (∀ i : V, α i))
    (proto : SKAProtocol V α m) :
    condEntropyRVReal (fun ω ↦ proto.keyFn ω.1 ω.2) (fun ω ↦ proto.transcript ω.1 ω.2)
        (proto.samplePMF P).toMeasure =
      Real.log (proto.keyCard : ℝ) - proto.secrecyGap P := by
  let μ := (proto.samplePMF P).toMeasure
  have hsh :
      condEntropyRVReal (fun ω ↦ proto.keyFn ω.1 ω.2) (fun ω ↦ proto.transcript ω.1 ω.2) μ =
        shannonEntropyRVReal (fun ω ↦ (proto.keyFn ω.1 ω.2, proto.transcript ω.1 ω.2)) μ -
          shannonEntropyRVReal (fun ω ↦ proto.transcript ω.1 ω.2) μ := by
    linarith [shannonEntropyRVReal_prod_eq_right
      (measurable_of_finite' (fun ω ↦ proto.keyFn ω.1 ω.2)).aemeasurable
      (measurable_of_finite' (fun ω ↦ proto.transcript ω.1 ω.2)).aemeasurable (P := μ)]
  have h1 : shannonEntropyRVReal (fun ω ↦ (proto.keyFn ω.1 ω.2, proto.transcript ω.1 ω.2)) μ =
      pmfShannonEntropyReal (proto.keyTranscriptPMF P) := by
    rw [shannonEntropyRVReal_def, PMF.toMeasure_map _ _ (measurable_of_finite' _),
      ← SKAProtocol.keyTranscriptPMF_def, shannonEntropyReal_toMeasure]
  have h2 : shannonEntropyRVReal (fun ω ↦ proto.transcript ω.1 ω.2) μ =
      pmfShannonEntropyReal ((proto.keyTranscriptPMF P).map Prod.snd) := by
    rw [shannonEntropyRVReal_def, PMF.toMeasure_map _ _ (measurable_of_finite' _),
      SKAProtocol.keyTranscriptPMF_def, PMF.map_comp, shannonEntropyReal_toMeasure]; rfl
  rw [hsh, h1, h2, ← pmfCondEntropyReal_def, SKAProtocol.secrecyGap_def]; ring

private lemma protocol_partition_ineq {V : Type*} [Fintype V] [DecidableEq V]
    {α : V → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] {A : Finset V} (P : PMF (∀ i : V, α i))
    {m : ℕ} (proto : SKAProtocol V α m) (part : Finpartition (Finset.univ : Finset V))
    (iMap : ∀ C : part.parts, {i : V // i ∈ C.1 ∧ i ∈ A}) :
    ((part.parts.card : ℝ) - 1) * (Real.log (proto.keyCard : ℝ) - proto.secrecyGap P) -
        ∑ C : part.parts,
          (Real.log 2 + proto.recoverErrorProb P (iMap C).1 * Real.log (proto.keyCard : ℝ)) ≤
      (m : ℝ) *
        ((∑ C ∈ part.parts, subsetEntropyReal P.toMeasure C) -
          subsetEntropyReal P.toMeasure Finset.univ) := by
  let μ := (proto.samplePMF P).toMeasure
  let keyRV := fun ω : OmegaSpace α proto.uCard m ↦ proto.keyFn ω.1 ω.2
  let transRV := fun ω : OmegaSpace α proto.uCard m ↦ proto.transcript ω.1 ω.2
  have htrans_pre : transRV = fun ω (s : Fin proto.rounds) ↦
      proto.roundMsg ω.1 ω.2 s.val (s.isLt.trans_le le_rfl) :=
    funext fun ω ↦ funext fun s ↦ congrFun (proto.transcript_def ω.1 ω.2) s
  have hF_parts := condEntropyRVReal_prefixTranscript_le P proto part proto.rounds le_rfl
  rw [← htrans_pre] at hF_parts
  have hF_univ : condEntropyRVReal transRV (viewRV proto Finset.univ) μ = 0 := by
    let gF : ViewSpace α proto.uCard m Finset.univ →
        ∀ t : Fin proto.rounds, Fin (proto.msgCard t) := fun v ↦
      proto.transcript (fun k i ↦ v.1 k ⟨i, Finset.mem_univ i⟩) (fun i ↦ v.2 ⟨i, Finset.mem_univ i⟩)
    have hgF : transRV = gF ∘ viewRV proto Finset.univ := rfl
    rw [hgF]
    exact condEntropyRVReal_comp_self (measurable_of_finite' gF)
      (measurable_of_finite' _).aemeasurable
  have hK_univ :
      condEntropyRVReal keyRV (fun ω ↦ (viewRV proto Finset.univ ω, transRV ω)) μ = 0 := by
    let gK : (ViewSpace α proto.uCard m Finset.univ ×
          ∀ t : Fin proto.rounds, Fin (proto.msgCard t)) → Fin proto.keyCard := fun p ↦
      proto.keyFn (fun k i ↦ p.1.1 k ⟨i, Finset.mem_univ i⟩) (fun i ↦ p.1.2 ⟨i, Finset.mem_univ i⟩)
    have hgK : keyRV = gK ∘ fun ω ↦ (viewRV proto Finset.univ ω, transRV ω) := rfl
    rw [hgK]
    exact condEntropyRVReal_comp_self (measurable_of_finite' gK)
      (measurable_of_finite' _).aemeasurable
  have hswap : ∀ S : Finset V, condEntropyRVReal (viewRV proto S) transRV μ =
      shannonEntropyRVReal (viewRV proto S) μ +
        condEntropyRVReal transRV (viewRV proto S) μ - shannonEntropyRVReal transRV μ := fun S ↦ by
    linarith only [shannonEntropyRVReal_prod_eq_right
      (measurable_of_finite' (viewRV proto S)).aemeasurable
      (measurable_of_finite' transRV).aemeasurable (P := μ),
      shannonEntropyRVReal_prod_eq_left (measurable_of_finite' (viewRV proto S)).aemeasurable
        (measurable_of_finite' transRV).aemeasurable (P := μ)]
  have hK_id : ∀ S : Finset V, condEntropyRVReal (viewRV proto S) transRV μ =
      condEntropyRVReal keyRV transRV μ +
        condEntropyRVReal (viewRV proto S) (fun ω ↦ (keyRV ω, transRV ω)) μ -
        condEntropyRVReal keyRV (fun ω ↦ (viewRV proto S ω, transRV ω)) μ := fun S ↦ by
    have h1 := condEntropyRVReal_prod_left (measurable_of_finite' keyRV).aemeasurable
      (measurable_of_finite' (viewRV proto S)).aemeasurable
      (measurable_of_finite' transRV).aemeasurable (P := μ)
    have h2 := condEntropyRVReal_prod_left (measurable_of_finite' (viewRV proto S)).aemeasurable
      (measurable_of_finite' keyRV).aemeasurable
      (measurable_of_finite' transRV).aemeasurable (P := μ)
    let eSwap : (Fin proto.keyCard × ViewSpace α proto.uCard m S) ≃ᵐ
        (ViewSpace α proto.uCard m S × Fin proto.keyCard) :=
      ⟨Equiv.prodComm _ _, measurable_of_finite' _, measurable_of_finite' _⟩
    have hcomm : condEntropyRVReal (fun ω ↦ (viewRV proto S ω, keyRV ω)) transRV μ =
        condEntropyRVReal (fun ω ↦ (keyRV ω, viewRV proto S ω)) transRV μ := by
      rw [← condEntropyRVReal_comp_equiv_left eSwap
        (measurable_of_finite' _).aemeasurable (measurable_of_finite' _).aemeasurable]; rfl
    linarith only [h1, h2, hcomm]
  have hupper : (∑ C ∈ part.parts, condEntropyRVReal (viewRV proto C) transRV μ) -
      condEntropyRVReal (viewRV proto Finset.univ) transRV μ ≤
      (m : ℝ) * ((∑ C ∈ part.parts, subsetEntropyReal P.toMeasure C) -
        subsetEntropyReal P.toMeasure Finset.univ) := by
    have hsum_parts : ∑ C ∈ part.parts, condEntropyRVReal (viewRV proto C) transRV μ =
        (∑ C ∈ part.parts, shannonEntropyRVReal (viewRV proto C) μ) +
          (∑ C ∈ part.parts, condEntropyRVReal transRV (viewRV proto C) μ) -
          (part.parts.card : ℝ) * shannonEntropyRVReal transRV μ := by
      simp_rw [hswap, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        nsmul_eq_mul]
    have huniv_eq : condEntropyRVReal (viewRV proto Finset.univ) transRV μ =
        shannonEntropyRVReal (viewRV proto Finset.univ) μ - shannonEntropyRVReal transRV μ := by
      rw [hswap Finset.univ, hF_univ, add_zero]
    have hrand_cancel : (∑ C ∈ part.parts, ∑ i ∈ C, pmfShannonEntropyReal (proto.randPMF i)) =
        ∑ i ∈ (Finset.univ : Finset V), pmfShannonEntropyReal (proto.randPMF i) := by
      rw [show (∑ C ∈ part.parts, ∑ i ∈ C, pmfShannonEntropyReal (proto.randPMF i)) =
            ∑ C ∈ part.parts, ∑ i ∈ id C, pmfShannonEntropyReal (proto.randPMF i) from rfl,
        ← Finset.sum_biUnion part.disjoint, part.biUnion_parts]
    have hview_diff : (∑ C ∈ part.parts, shannonEntropyRVReal (viewRV proto C) μ) -
        shannonEntropyRVReal (viewRV proto Finset.univ) μ =
        (m : ℝ) * ((∑ C ∈ part.parts, subsetEntropyReal P.toMeasure C) -
          subsetEntropyReal P.toMeasure Finset.univ) := by
      dsimp only [μ]
      simp_rw [shannonEntropyRVReal_viewRV, Finset.sum_add_distrib, ← Finset.mul_sum, hrand_cancel]
      ring
    linarith only [hsum_parts, huniv_eq, hview_diff, hF_parts]
  have hlower : ((part.parts.card : ℝ) - 1) * (Real.log (proto.keyCard : ℝ) - proto.secrecyGap P) -
        ∑ C : part.parts,
          (Real.log 2 + proto.recoverErrorProb P (iMap C).1 * Real.log (proto.keyCard : ℝ)) ≤
      (∑ C ∈ part.parts, condEntropyRVReal (viewRV proto C) transRV μ) -
        condEntropyRVReal (viewRV proto Finset.univ) transRV μ := by
    have hsum_K : ∑ C ∈ part.parts, condEntropyRVReal (viewRV proto C) transRV μ =
        (part.parts.card : ℝ) * condEntropyRVReal keyRV transRV μ +
          (∑ C ∈ part.parts, condEntropyRVReal (viewRV proto C) (fun ω ↦ (keyRV ω, transRV ω)) μ) -
          ∑ C ∈ part.parts,
            condEntropyRVReal keyRV (fun ω ↦ (viewRV proto C ω, transRV ω)) μ := by
      simp_rw [hK_id, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        nsmul_eq_mul]
    have huniv_K : condEntropyRVReal (viewRV proto Finset.univ) transRV μ =
        condEntropyRVReal keyRV transRV μ +
          condEntropyRVReal (viewRV proto Finset.univ) (fun ω ↦ (keyRV ω, transRV ω)) μ := by
      rw [hK_id Finset.univ, hK_univ, sub_zero]
    have hsubadd := condEntropyRVReal_viewUniv_le_sum_parts (P := P) proto part
      (fun ω ↦ (keyRV ω, transRV ω))
    have hfano_sum :
        ∑ C ∈ part.parts, condEntropyRVReal keyRV (fun ω ↦ (viewRV proto C ω, transRV ω)) μ ≤
          ∑ C : part.parts,
            (Real.log 2 + proto.recoverErrorProb P (iMap C).1 * Real.log (proto.keyCard : ℝ)) := by
      rw [← Finset.sum_coe_sort part.parts
        (fun C ↦ condEntropyRVReal keyRV (fun ω ↦ (viewRV proto C ω, transRV ω)) μ)]
      exact Finset.sum_le_sum fun C _ ↦ condEntropyRVReal_key_le_fano P proto (iMap C).2.1
    rw [condEntropyRVReal_key_transcript_eq] at hsum_K huniv_K
    linarith only [hsum_K, huniv_K, hsubadd, hfano_sum]
  exact hlower.trans hupper

/-- **Csiszár–Narayan interactive SKA partition converse** (Eq. (4), `main.tex:289–300`):
any achievable secret-key rate `R` for active terminal set `A` is bounded above by
`partitionDivBound P part` for every partition `part` with `2 ≤ part.parts.card` whose parts all
intersect `A`. -/
theorem isAchievableSKARate_le_partitionDivBound {V : Type*} [Fintype V] [DecidableEq V]
    {α : V → Type*} [∀ i, Fintype (α i)] {A : Finset V} {P : PMF (∀ i : V, α i)} {R : ℝ}
    (hR : IsAchievableSKARate A P R) (part : Finpartition (Finset.univ : Finset V))
    (hpart : 2 ≤ part.parts.card) (hA : ∀ C ∈ part.parts, (C ∩ A).Nonempty) :
    R ≤ partitionDivBound P part := by
  classical
  let _ : ∀ i, MeasurableSpace (α i) := fun _ ↦ ⊤
  have _ : ∀ i, MeasurableSingletonClass (α i) := fun _ ↦ ⟨fun _ ↦ trivial⟩
  rw [isAchievableSKARate_def] at hR
  obtain ⟨seq, hvalid, hrate⟩ := hR
  rw [isValidSKAProtocolFamily_def] at hvalid
  obtain ⟨hsec, herr⟩ := hvalid
  let iMap : ∀ C : part.parts, {i : V // i ∈ C.1 ∧ i ∈ A} := fun C ↦
    ⟨Classical.choose (hA C.1 C.2),
      (Finset.mem_inter.mp (Classical.choose_spec (hA C.1 C.2))).1,
      (Finset.mem_inter.mp (Classical.choose_spec (hA C.1 C.2))).2⟩
  let M : ℝ := (part.parts.card : ℝ) - 1
  let B : ℝ := (∑ C ∈ part.parts, subsetEntropyReal P.toMeasure C) -
    subsetEntropyReal P.toMeasure Finset.univ
  have hM_pos : 0 < M := by
    have h2 : (2 : ℝ) ≤ part.parts.card := by exact_mod_cast hpart
    dsimp only [M]; linarith only [h2]
  let lhs : ℕ → ℝ := fun m ↦
    (M - ∑ C : part.parts, (seq m).recoverErrorProb P (iMap C).1) *
        ((m : ℝ)⁻¹ * Real.log ((seq m).keyCard : ℝ)) -
      M * ((m : ℝ)⁻¹ * (seq m).secrecyGap P) - (part.parts.card : ℝ) * Real.log 2 * (m : ℝ)⁻¹
  have hev : ∀ᶠ m in atTop, lhs m ≤ B := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    have hmul := mul_le_mul_of_nonneg_left (protocol_partition_ineq P (seq m) part iMap)
      (inv_nonneg.mpr hm_pos.le)
    have hsimp_lhs : (m : ℝ)⁻¹ * (M * (Real.log ((seq m).keyCard : ℝ) - (seq m).secrecyGap P) -
        ∑ C : part.parts, (Real.log 2 + (seq m).recoverErrorProb P (iMap C).1 *
          Real.log ((seq m).keyCard : ℝ))) = lhs m := by
      dsimp only [lhs]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
        nsmul_eq_mul, ← Finset.sum_mul]; ring
    rw [hsimp_lhs, show (m : ℝ)⁻¹ * ((m : ℝ) * B) = B by
      rw [← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]] at hmul
    exact hmul
  have hsum_err : Tendsto (fun m ↦ ∑ C : part.parts, (seq m).recoverErrorProb P (iMap C).1)
      atTop (nhds 0) := by
    simpa using tendsto_finsetSum Finset.univ fun C _ ↦ herr (iMap C).1 (iMap C).2.2
  have hlhs_lim : Tendsto lhs atTop (nhds (M * R)) := by
    have h1 := (((tendsto_const_nhds (x := M)).sub hsum_err).mul hrate).sub
      ((tendsto_const_nhds (x := M)).mul hsec)
    have h2 := h1.sub ((tendsto_const_nhds (x := (part.parts.card : ℝ) * Real.log 2)).mul
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
    have hlim_val : (M - 0) * R - M * 0 - (part.parts.card : ℝ) * Real.log 2 * 0 = M * R := by ring
    exact hlim_val ▸ h2
  have hMR : M * R ≤ B := le_of_tendsto hlhs_lim hev
  rw [partitionDivBound_def]; dsimp only
  change R ≤ M⁻¹ * B
  exact (le_inv_mul_iff₀ hM_pos).mpr (by linarith only [hMR])

/-- Secret key capacity `secretKeyCapacity A P` is bounded above by `partitionDivBound P part` for
every partition `part` with `2 ≤ part.parts.card` whose parts all intersect `A` (Eq. (4)). -/
theorem secretKeyCapacity_le_partitionDivBound {V : Type*} [Fintype V] [DecidableEq V]
    {α : V → Type*} [∀ i, Fintype (α i)] {A : Finset V} {P : PMF (∀ i : V, α i)}
    (part : Finpartition (Finset.univ : Finset V)) (hpart : 2 ≤ part.parts.card)
    (hA : ∀ C ∈ part.parts, (C ∩ A).Nonempty) :
    secretKeyCapacity A P ≤ partitionDivBound P part := by
  rw [secretKeyCapacity_def]
  exact csSup_le ⟨0, isAchievableSKARate_zero A P⟩ fun _ hR ↦
    isAchievableSKARate_le_partitionDivBound hR part hpart hA

end PartitionConverse

/-! ### 3. MDS Subset Entropy Formula -/

section MDSSubsetEntropy

/-- **MDS subset entropy formula** (`main.tex:333`): for an MDS linear code `C` of dimension
`k = Module.finrank F C` over a finite field `F`, every coordinate subset `S` satisfies
$H(Z_S) = \min(|S|, k) \log |F|$ under `linearCodeSourcePMF C`. -/
theorem subsetEntropyReal_linearCodeSourcePMF_of_isMDS {F V : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Fintype V] {C : TauCeti.LinearCode F V}
    (hMDS : TauCeti.IsMDS C) (S : Finset V) :
    let _ : MeasurableSpace F := ⊤
    subsetEntropyReal (linearCodeSourcePMF C).toMeasure S =
      (min S.card (Module.finrank F C) : ℝ) * Real.log (Fintype.card F) := by
  intro _
  let _ : DecidableEq V := Classical.decEq V
  have _ : MeasurableSingletonClass F := ⟨fun _ ↦ trivial⟩
  let _ : Fintype C := Fintype.ofFinite C
  have _ : Nonempty C := ⟨0⟩
  have _ : Nonempty (S → F) := ⟨fun _ ↦ 0⟩
  let k := Module.finrank F C
  have hk_le : k ≤ Fintype.card V := by
    simpa only [k, Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  have hinfo : ∀ T : Finset V, T.card = k → TauCeti.IsInformationSet C (T : Set V) := fun T hT ↦
    (TauCeti.isMDS_iff_forall_isInformationSet hMDS.ne_bot).mp hMDS (T : Set V)
      (by simpa [Set.ncard_coe_finset] using hT)
  have hmeas_res : Measurable (S.restrict : (V → F) → (S → F)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  have hmeas_val : Measurable (Subtype.val : C → (V → F)) := measurable_of_finite' _
  rw [subsetEntropyReal_eq_shannonEntropyReal, linearCodeSourcePMF_eq C,
    ← PMF.toMeasure_map Subtype.val (PMF.uniformFintype C) hmeas_val,
    Measure.map_map hmeas_res hmeas_val,
    PMF.toMeasure_map (S.restrict ∘ Subtype.val) (PMF.uniformFintype C)
      (hmeas_res.comp hmeas_val), shannonEntropyReal_toMeasure]
  by_cases hkS : k ≤ S.card
  · obtain ⟨T, hTS, hT_card⟩ := Finset.exists_subset_card_eq hkS
    have hT := hinfo T hT_card
    have hinj : Function.Injective (S.restrict ∘ Subtype.val : C → (S → F)) :=
      fun c₁ c₂ heq ↦ hT.ext fun i ↦ congrFun heq ⟨i.1, hTS i.2⟩
    rw [pmfShannonEntropyReal_uniform_of_inj _ hinj _ rfl,
      Module.card_eq_pow_finrank (K := F) (V := C), Nat.cast_pow, Real.log_pow,
      min_eq_right (Nat.cast_le.mpr hkS)]
  · have hSk : S.card ≤ k := Nat.le_of_not_ge hkS
    obtain ⟨T, hST, hT_card⟩ := Finset.exists_superset_card_eq hSk hk_le
    have hT := hinfo T hT_card
    let πS : C →ₗ[F] (S → F) :=
      { toFun c := S.restrict c.1, map_add' _ _ := rfl, map_smul' _ _ := rfl }
    have hsurj : Function.Surjective πS := fun y ↦ by
      let yT : ↥(T : Set V) → F := fun i ↦ if hi : i.1 ∈ S then y ⟨i.1, hi⟩ else 0
      obtain ⟨c, hc⟩ := hT.surjective yT
      refine ⟨c, funext fun i ↦ ?_⟩
      change (c : V → F) i.1 = y i
      simpa [yT, i.2] using congrFun hc ⟨i.1, hST i.2⟩
    let K := LinearMap.ker πS
    let _ : Fintype K := Fintype.ofFinite K
    have hcard_eq : Fintype.card C = Fintype.card K * Fintype.card (S → F) := by
      have hdim := LinearMap.finrank_range_add_finrank_ker πS
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hdim
      rw [Module.card_eq_pow_finrank (K := F) (V := C),
        Module.card_eq_pow_finrank (K := F) (V := K),
        Module.card_eq_pow_finrank (K := F) (V := S → F), ← pow_add, add_comm, hdim]
    have hunif : (PMF.uniformFintype C).map (S.restrict ∘ Subtype.val) =
        PMF.uniformFintype (S → F) := by
      ext y
      obtain ⟨c₀, hc₀⟩ := hsurj y
      rw [PMF.map_apply, PMF.uniformFintype_apply, tsum_fintype]
      have heq_fib :
          (Finset.univ.filter fun c : C ↦ y = (S.restrict ∘ Subtype.val) c).card =
            Fintype.card K := by
        rw [← Fintype.card_coe]
        refine Fintype.card_congr
          { toFun c := ⟨c.1 - c₀, by
              have hmem := (Finset.mem_filter.mp c.2).2
              rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
              exact hmem.symm.trans hc₀.symm⟩
            invFun z := ⟨c₀ + z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have hz : πS z.1 = 0 := z.2
              have hadd : πS (c₀ + z.1) = y := by rw [map_add, hz, add_zero, hc₀]
              exact hadd.symm⟩⟩
            left_inv c := Subtype.ext (add_sub_cancel c₀ c.1)
            right_inv z := Subtype.ext (add_sub_cancel_left c₀ z.1) }
      trans ((Finset.univ.filter fun c : C ↦ y = (S.restrict ∘ Subtype.val) c).card : ℝ≥0∞) *
          (Fintype.card C : ℝ≥0∞)⁻¹
      · rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        split_ifs <;> simp [PMF.uniformFintype_apply]
      · rw [heq_fib, hcard_eq, Nat.cast_mul,
          ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
            (Or.inr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)), ← mul_assoc,
          ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
            (ENNReal.natCast_ne_top _), one_mul]
    rw [hunif, (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype (S → F))).mpr rfl,
      Fintype.card_fun, Fintype.card_coe, Nat.cast_pow, Real.log_pow,
      min_eq_left (Nat.cast_le.mpr hSk)]

end MDSSubsetEntropy

/-! ### 4. Chan et al. MMI, Theorem 2 Upper Bound, and Proposition 1 -/

section ChanMMIAndHelpers

/-- Chan et al. multivariate mutual information (Eq. (6), `main.tex:302–330`):
$I(Z_V) = \inf_{\mathcal{P} \in \Pi'(V)} I_{\mathcal{P}}(Z_V)$ over all partitions $\mathcal{P}$
of `Finset.univ : Finset V` into at least `2` nonempty parts. -/
def chanMMI {V : Type*} [Fintype V] [DecidableEq V] {α : V → Type*} [∀ i, Fintype (α i)]
    (P : PMF (∀ i : V, α i)) : ℝ :=
  sInf {r : ℝ | ∃ part : Finpartition (Finset.univ : Finset V),
    2 ≤ part.parts.card ∧ r = partitionDivBound P part}

/-- Definitional unfolding of `chanMMI`. -/
theorem chanMMI_def {V : Type*} [Fintype V] [DecidableEq V] {α : V → Type*} [∀ i, Fintype (α i)]
    (P : PMF (∀ i : V, α i)) :
    chanMMI P =
      sInf {r : ℝ | ∃ part : Finpartition (Finset.univ : Finset V),
        2 ≤ part.parts.card ∧ r = partitionDivBound P part} := by
  rfl

/-- In the no-helper setting (`A = Finset.univ`) with at least `2` terminals, secret key capacity is
bounded above by Chan et al.'s multivariate mutual information `chanMMI P`. -/
theorem secretKeyCapacity_le_chanMMI {V : Type*} [Fintype V] [DecidableEq V] {α : V → Type*}
    [∀ i, Fintype (α i)] (hV : 2 ≤ Fintype.card V) (P : PMF (∀ i : V, α i)) :
    secretKeyCapacity Finset.univ P ≤ chanMMI P := by
  rw [chanMMI_def]
  refine le_csInf ⟨partitionDivBound P ⊥, ⊥, by simpa [Finpartition.card_bot] using hV, rfl⟩ ?_
  rintro r ⟨part, hpart, rfl⟩
  exact secretKeyCapacity_le_partitionDivBound part hpart fun C hC ↦
    by simpa [Finset.inter_univ] using part.nonempty_of_mem_parts hC

private lemma partitionDivBound_linearCodeSourcePMF_of_isMDS {F V : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Fintype V] [DecidableEq V] {C : TauCeti.LinearCode F V}
    (hMDS : TauCeti.IsMDS C) (part : Finpartition (Finset.univ : Finset V)) :
    partitionDivBound (linearCodeSourcePMF C) part =
      ((part.parts.card : ℝ) - 1)⁻¹ *
        ((∑ P₀ ∈ part.parts, min (P₀.card : ℝ) (Module.finrank F C : ℝ)) -
          (Module.finrank F C : ℝ)) * Real.log (Fintype.card F) := by
  have hk_le : Module.finrank F C ≤ Fintype.card V := by
    simpa only [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  rw [partitionDivBound_def]; dsimp only
  simp_rw [subsetEntropyReal_linearCodeSourcePMF_of_isMDS hMDS]
  rw [Finset.card_univ, min_eq_right (Nat.cast_le.mpr hk_le), ← Finset.sum_mul, ← sub_mul,
    ← mul_assoc]

/-- Exact Chan et al. MMI value for an MDS linear-code source (`main.tex:331–359`): when
`2 ≤ Fintype.card V` and `hMDS : TauCeti.IsMDS C`, $I(Z_V) = \frac{n - k}{n - 1} \log q$. -/
theorem chanMMI_linearCodeSourcePMF_of_isMDS {F V : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype V] [DecidableEq V] (hV : 2 ≤ Fintype.card V) {C : TauCeti.LinearCode F V}
    (hMDS : TauCeti.IsMDS C) :
    chanMMI (linearCodeSourcePMF C) =
      (((Fintype.card V - Module.finrank F C : ℕ) : ℝ) / ((Fintype.card V - 1 : ℕ) : ℝ)) *
        Real.log (Fintype.card F) := by
  let n := Fintype.card V
  let k := Module.finrank F C
  let q := Fintype.card F
  have _ : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hMDS.ne_bot
  have hk_pos : 1 ≤ k := Module.finrank_pos
  have hk_le : k ≤ n := by
    simpa only [k, n, Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  have hlog_nn : 0 ≤ Real.log q := Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
  have hbot_mem : partitionDivBound (linearCodeSourcePMF C) ⊥ ∈
      {r : ℝ | ∃ part : Finpartition (Finset.univ : Finset V),
        2 ≤ part.parts.card ∧ r = partitionDivBound (linearCodeSourcePMF C) part} :=
    ⟨⊥, by simpa [Finpartition.card_bot] using hV, rfl⟩
  have hbot_eq : partitionDivBound (linearCodeSourcePMF C) ⊥ =
      (((n - k : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) * Real.log q := by
    rw [partitionDivBound_linearCodeSourcePMF_of_isMDS hMDS ⊥, Finpartition.card_bot,
      Finset.card_univ]
    have hsum1 : ∑ P₀ ∈ (⊥ : Finpartition (Finset.univ : Finset V)).parts,
        min (P₀.card : ℝ) (k : ℝ) = (n : ℝ) := by
      have hc : ∀ P₀ ∈ (⊥ : Finpartition (Finset.univ : Finset V)).parts,
          min (P₀.card : ℝ) (k : ℝ) = 1 := fun P₀ hP₀ ↦ by
        obtain ⟨a, _, rfl⟩ := Finpartition.mem_bot_iff.mp hP₀
        rw [Finset.card_singleton, Nat.cast_one, min_eq_left (by exact_mod_cast hk_pos)]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, Finpartition.card_bot, Finset.card_univ,
        nsmul_eq_mul, mul_one]
    rw [hsum1, Nat.cast_sub hk_le, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, div_eq_inv_mul]
  rw [chanMMI_def]
  refine le_antisymm ?_ (le_csInf ⟨_, hbot_mem⟩ ?_)
  · rw [← hbot_eq]
    exact csInf_le ⟨0, by rintro r ⟨part, hpart, rfl⟩; exact partitionDivBound_nonneg _ hpart⟩
      hbot_mem
  · rintro r ⟨part, hpart, rfl⟩
    rw [partitionDivBound_linearCodeSourcePMF_of_isMDS hMDS part]
    refine mul_le_mul_of_nonneg_right ?_ hlog_nn
    let m := part.parts.card
    have hm_le : m ≤ n := calc m = ∑ _ ∈ part.parts, 1 := by simp [m]
      _ ≤ ∑ P₀ ∈ part.parts, P₀.card :=
          Finset.sum_le_sum fun P₀ hP₀ ↦ (part.nonempty_of_mem_parts hP₀).card_pos
      _ = n := by simpa [n] using part.sum_card_parts
    have hm_sub_pos : (0 : ℝ) < (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast hpart
      linarith
    have hn_sub_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hV
      linarith
    rw [Nat.cast_sub hk_le, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    by_cases hall : ∀ P₀ ∈ part.parts, P₀.card ≤ k
    · have hsum_le : ∑ P₀ ∈ part.parts, min (P₀.card : ℝ) (k : ℝ) = (n : ℝ) := by
        rw [Finset.sum_congr rfl (fun P₀ hP₀ ↦ min_eq_left (Nat.cast_le.mpr (hall P₀ hP₀))),
          ← Nat.cast_sum, part.sum_card_parts, Finset.card_univ]
      rw [hsum_le, div_eq_inv_mul]
      have hnk_nn : (0 : ℝ) ≤ (n : ℝ) - k := by
        have : (k : ℝ) ≤ n := by exact_mod_cast hk_le
        linarith
      exact mul_le_mul_of_nonneg_right
        (inv_anti₀ hm_sub_pos (sub_le_sub_right (Nat.cast_le.mpr hm_le) 1)) hnk_nn
    · push Not at hall
      obtain ⟨P₀, hP₀, hkP₀⟩ := hall
      have hrest : ∑ _ ∈ part.parts.erase P₀, (1 : ℝ) ≤
          ∑ P ∈ part.parts.erase P₀, min (P.card : ℝ) (k : ℝ) :=
        Finset.sum_le_sum fun P hP ↦ le_min (by
          exact_mod_cast (part.nonempty_of_mem_parts (Finset.mem_of_mem_erase hP)).card_pos)
          (by exact_mod_cast hk_pos)
      have hsum_ge : (k : ℝ) + ((m : ℝ) - 1) ≤ ∑ P ∈ part.parts, min (P.card : ℝ) (k : ℝ) := by
        rw [← Finset.add_sum_erase part.parts _ hP₀, min_eq_right (Nat.cast_le.mpr hkP₀.le)]
        have hc : ∑ _ ∈ part.parts.erase P₀, (1 : ℝ) = (m : ℝ) - 1 := by
          rw [Finset.sum_const, Finset.card_erase_of_mem hP₀, nsmul_eq_mul, mul_one,
            Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
        linarith only [hrest, hc]
      have hge1 : 1 ≤ ((m : ℝ) - 1)⁻¹ * ((∑ P ∈ part.parts, min (P.card : ℝ) (k : ℝ)) - k) := by
        calc (1 : ℝ) = ((m : ℝ) - 1)⁻¹ * ((m : ℝ) - 1) := (inv_mul_cancel₀ hm_sub_pos.ne').symm
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hsum_ge])
              (inv_nonneg.mpr hm_sub_pos.le)
      have h1k : (1 : ℝ) ≤ k := by exact_mod_cast hk_pos
      have hle1 : ((n : ℝ) - k) / ((n : ℝ) - 1) ≤ 1 := (div_le_one hn_sub_pos).mpr (by linarith)
      exact hle1.trans hge1

/-- **Theorem 2 upper bound** (`main.tex:285–359`): for an `(n, k)` MDS linear code `C` over `F`
with `2 ≤ n` and all terminals active (`A = Finset.univ`),
$C_{\mathrm{S}}(\mathrm{univ}, Z_V) \le \frac{n - k}{n - 1} \log |F|$. -/
theorem secretKeyCapacity_le_of_isMDS {F V : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype V] (hV : 2 ≤ Fintype.card V) {C : TauCeti.LinearCode F V}
    (hMDS : TauCeti.IsMDS C) :
    secretKeyCapacity Finset.univ (linearCodeSourcePMF C) ≤
      (((Fintype.card V - Module.finrank F C : ℕ) : ℝ) / ((Fintype.card V - 1 : ℕ) : ℝ)) *
        Real.log (Fintype.card F) := by
  let _ : DecidableEq V := Classical.decEq V
  exact (secretKeyCapacity_le_chanMMI hV (linearCodeSourcePMF C)).trans_eq
    (chanMMI_linearCodeSourcePMF_of_isMDS hV hMDS)

/-- Explicit helper-setting partition (Proposition 1, `main.tex:369–386`): fixes one active
terminal `a₀ ∈ A` grouped with all helpers `Finset.univ \ A`, and places every remaining active
terminal `a ∈ A.erase a₀` into a singleton part `{a}`. -/
def helperPartition {V : Type*} [Fintype V] [DecidableEq V] (A : Finset V) (hA : 2 ≤ A.card) :
    Finpartition (Finset.univ : Finset V) :=
  let a₀ : V := Classical.choose (Finset.card_pos.mp (by omega : 0 < A.card))
  let P₀ : Finset V := insert a₀ (Finset.univ \ A)
  let parts : Finset (Finset V) := insert P₀ ((A.erase a₀).image singleton)
  Finpartition.ofExistsUnique parts (fun _ _ ↦ Finset.subset_univ _)
    (fun v _ ↦ by
      have ha₀ : a₀ ∈ A := Classical.choose_spec (Finset.card_pos.mp (by omega : 0 < A.card))
      by_cases hv : v ∈ A
      · by_cases hva : v = a₀
        · subst hva
          refine ⟨P₀, ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩, ?_⟩
          rintro t ⟨ht, hvt⟩
          rcases Finset.mem_insert.mp ht with rfl | ht'
          · rfl
          · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht'
            exact False.elim ((Finset.ne_of_mem_erase ha) (Finset.mem_singleton.mp hvt).symm)
        · refine ⟨{v}, ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
              (Finset.mem_erase.mpr ⟨hva, hv⟩)), Finset.mem_singleton_self v⟩, ?_⟩
          rintro t ⟨ht, hvt⟩
          rcases Finset.mem_insert.mp ht with rfl | ht'
          · rcases Finset.mem_insert.mp hvt with h | h <;>
              exact False.elim (by first | exact hva h | exact (Finset.mem_sdiff.mp h).2 hv)
          · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp ht'
            rw [Finset.mem_singleton.mp hvt]
      · refine ⟨P₀, ⟨Finset.mem_insert_self _ _,
            Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩)⟩, ?_⟩
        rintro t ⟨ht, hvt⟩
        rcases Finset.mem_insert.mp ht with rfl | ht'
        · rfl
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht'
          rw [← Finset.mem_singleton.mp hvt] at ha
          exact False.elim (hv (Finset.mem_of_mem_erase ha)))
    (fun hmem ↦ by
      rcases Finset.mem_insert.mp hmem with h0 | h0
      · exact Finset.insert_ne_empty _ _ h0.symm
      · obtain ⟨a, _, ha⟩ := Finset.mem_image.mp h0; exact Finset.singleton_ne_empty a ha)

private lemma helperPart0_not_mem {V : Type*} [Fintype V] [DecidableEq V] (A : Finset V)
    (a₀ : V) :
    insert a₀ (Finset.univ \ A) ∉ (A.erase a₀).image (singleton : V → Finset V) := by
  intro hmem
  obtain ⟨a, ha, hpa⟩ := Finset.mem_image.mp hmem
  have ha₀_mem : a₀ ∈ ({a} : Finset V) := hpa ▸ Finset.mem_insert_self a₀ (Finset.univ \ A)
  exact (Finset.ne_of_mem_erase ha) (Finset.mem_singleton.mp ha₀_mem).symm

/-- Number of parts in `helperPartition A hA` equals `A.card`. -/
theorem helperPartition_card_parts {V : Type*} [Fintype V] [DecidableEq V] (A : Finset V)
    (hA : 2 ≤ A.card) : (helperPartition A hA).parts.card = A.card := by
  let a₀ : V := Classical.choose (Finset.card_pos.mp (by omega : 0 < A.card))
  have ha₀ : a₀ ∈ A := Classical.choose_spec (Finset.card_pos.mp (by omega : 0 < A.card))
  change (insert (insert a₀ (Finset.univ \ A))
    ((A.erase a₀).image (singleton : V → Finset V))).card = A.card
  rw [Finset.card_insert_of_notMem (helperPart0_not_mem A a₀),
    Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_erase_of_mem ha₀]
  omega

/-- Every part of `helperPartition A hA` intersects the active terminal set `A`. -/
theorem helperPartition_inter_nonempty {V : Type*} [Fintype V] [DecidableEq V] (A : Finset V)
    (hA : 2 ≤ A.card) : ∀ C ∈ (helperPartition A hA).parts, (C ∩ A).Nonempty := by
  let a₀ : V := Classical.choose (Finset.card_pos.mp (by omega : 0 < A.card))
  have ha₀ : a₀ ∈ A := Classical.choose_spec (Finset.card_pos.mp (by omega : 0 < A.card))
  intro C hC
  rcases Finset.mem_insert.mp hC with rfl | hC'
  · exact ⟨a₀, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, ha₀⟩⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hC'
    exact ⟨a, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self a, Finset.mem_of_mem_erase ha⟩⟩

/-- **Proposition 1 (Helper-setting capacity upper bound, `main.tex:362–392`)**: for an `(n, k)`
MDS linear code `C` over `F`, an active terminal set `A` with `2 ≤ A.card`, and
`h = (Finset.univ \ A).card` helpers:
* if `k ≤ h + 1`, then $C_{\mathrm{S}}(A, Z_V) \le \log |F|$;
* if `h + 1 < k`, then $C_{\mathrm{S}}(A, Z_V) \le \frac{n - k}{|A| - 1} \log |F|$. -/
theorem prop1_helper_capacity_upper_bound {F V : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype V] [DecidableEq V] (A : Finset V) (hA : 2 ≤ A.card) {C : TauCeti.LinearCode F V}
    (hMDS : TauCeti.IsMDS C) :
    (Module.finrank F C ≤ (Finset.univ \ A).card + 1 →
      secretKeyCapacity A (linearCodeSourcePMF C) ≤ Real.log (Fintype.card F)) ∧
    ((Finset.univ \ A).card + 1 < Module.finrank F C →
      secretKeyCapacity A (linearCodeSourcePMF C) ≤
        (((Fintype.card V - Module.finrank F C : ℕ) : ℝ) / ((A.card - 1 : ℕ) : ℝ)) *
          Real.log (Fintype.card F)) := by
  let part := helperPartition A hA
  have hbound : secretKeyCapacity A (linearCodeSourcePMF C) ≤
      partitionDivBound (linearCodeSourcePMF C) part :=
    secretKeyCapacity_le_partitionDivBound part
      ((helperPartition_card_parts A hA) ▸ hA) (helperPartition_inter_nonempty A hA)
  let a₀ : V := Classical.choose (Finset.card_pos.mp (by omega : 0 < A.card))
  have ha₀ : a₀ ∈ A := Classical.choose_spec (Finset.card_pos.mp (by omega : 0 < A.card))
  let P₀ : Finset V := insert a₀ (Finset.univ \ A)
  let k := Module.finrank F C
  let h := (Finset.univ \ A).card
  have _ : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hMDS.ne_bot
  have hk_pos : 1 ≤ k := Module.finrank_pos
  have hk_le : k ≤ Fintype.card V := by
    simpa only [k, Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  have hP₀_card : P₀.card = h + 1 := by
    rw [Finset.card_insert_of_notMem fun hm ↦ (Finset.mem_sdiff.mp hm).2 ha₀, add_comm]
  have hsum_single : ∑ Q ∈ (A.erase a₀).image (singleton : V → Finset V),
      min (Q.card : ℝ) (k : ℝ) = ((A.card - 1 : ℕ) : ℝ) := by
    have hc : ∀ Q ∈ (A.erase a₀).image (singleton : V → Finset V),
        min (Q.card : ℝ) (k : ℝ) = 1 := fun Q hQ ↦ by
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hQ
      rw [Finset.card_singleton, Nat.cast_one, min_eq_left (by exact_mod_cast hk_pos)]
    rw [Finset.sum_congr rfl hc, Finset.sum_const,
      Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_erase_of_mem ha₀,
      nsmul_eq_mul, mul_one]
  have hpart_val : partitionDivBound (linearCodeSourcePMF C) part =
      (((A.card - 1 : ℕ) : ℝ)⁻¹ * (min ((h + 1 : ℕ) : ℝ) (k : ℝ) +
        ((A.card - 1 : ℕ) : ℝ) - k)) * Real.log (Fintype.card F) := by
    rw [partitionDivBound_linearCodeSourcePMF_of_isMDS hMDS part, helperPartition_card_parts A hA,
      show ∑ Q ∈ part.parts, min (Q.card : ℝ) (k : ℝ) =
        min ((h + 1 : ℕ) : ℝ) (k : ℝ) + ((A.card - 1 : ℕ) : ℝ) by
        change ∑ Q ∈ insert P₀ ((A.erase a₀).image (singleton : V → Finset V)), _ = _
        rw [Finset.sum_insert (helperPart0_not_mem A a₀), hP₀_card, hsum_single],
      Nat.cast_sub (by omega : 1 ≤ A.card), Nat.cast_one]
  have hA1_pos : (0 : ℝ) < ((A.card - 1 : ℕ) : ℝ) := by
    have : 1 ≤ A.card - 1 := by omega
    exact_mod_cast this
  have hn_eq : h + A.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_left,
      Finset.sdiff_union_of_subset (Finset.subset_univ A), Finset.card_univ]
  refine ⟨fun hk_le_h ↦ hbound.trans_eq ?_, fun hh_lt_k ↦ hbound.trans_eq ?_⟩
  · rw [hpart_val, min_eq_right (Nat.cast_le.mpr hk_le_h),
      show (k : ℝ) + ((A.card - 1 : ℕ) : ℝ) - k = ((A.card - 1 : ℕ) : ℝ) by ring,
      inv_mul_cancel₀ hA1_pos.ne', one_mul]
  · rw [hpart_val, min_eq_left (Nat.cast_le.mpr hh_lt_k.le)]
    have hnum : ((h + 1 : ℕ) : ℝ) + ((A.card - 1 : ℕ) : ℝ) - k =
        ((Fintype.card V - k : ℕ) : ℝ) := by
      rw [Nat.cast_sub hk_le, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ A.card), Nat.cast_one]
      have hcast : (h : ℝ) + (A.card : ℝ) = (Fintype.card V : ℝ) := by exact_mod_cast hn_eq
      linarith only [hcast]
    rw [hnum, ← div_eq_inv_mul]

end ChanMMIAndHelpers

end Papers.arxiv_2512_18025

end
