module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuya Kawamata, Kosuke Mitarai, Keisuke
   Fujii, "Quasi-Monte Carlo Method for Linear Combination Unitaries via Classical
   Post-Processing", arXiv:2509.14451, https://arxiv.org/abs/2509.14451. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14451.HaltonDiscrepancy
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Mixed Partial Derivatives, Face Integrals, and Hardy–Krause Variation

This module provides the multivariable calculus infrastructure supporting Section III.A
(`main.tex:276-287`) of Kawamata, Mitarai, and Fujii (`arXiv:2509.14451`): coordinate face
integrals, iterated mixed partial derivatives $\partial^{|r|} h / \partial \mathbf{x}_r$, the
regularity class $C^{1,\dots,1}(V)$ closed under ring operations and coordinatewise $C^1$
reparameterizations, and the Hardy–Krause variation $V_{\mathrm{HK}}(h; V)$.

## Main definitions

* `Papers.arxiv_2509_14451.openHyperrect`: open hyperrectangle
  $\prod_{j=0}^{d-1} (u_j, v_j)$.
* `Papers.arxiv_2509_14451.faceEmbed` and `Papers.arxiv_2509_14451.faceIntegral`: face
  embedding and Lebesgue integral over $V_r = \prod_{j \in r} [a_j, b_j]$ with coordinates outside
  $r$ pinned to $\mathbf{b}$.
* `Papers.arxiv_2509_14451.mixedPartial`: iterated mixed partial derivative
  $\partial^{|r|} h / \partial \mathbf{x}_r$.
* `Papers.arxiv_2509_14451.HasMixedPartialsOn`: the class $C^{1,\dots,1}(V)$ on an open
  neighborhood of `hyperrect a b`.
* `Papers.arxiv_2509_14451.hardyKrauseVariation` and
  `Papers.arxiv_2509_14451.hardyKrauseVariationUnitCube`: Hardy–Krause variation
  $V_{\mathrm{HK}}(h; V)$ anchored at the upper corner $\mathbf{b}$ of $V$.

## Main results

* `Papers.arxiv_2509_14451.faceIntegral_succ_of_mem` and
  `Papers.arxiv_2509_14451.faceIntegral_succ_of_notMem`: Fubini splitting of face integrals.
* `Papers.arxiv_2509_14451.HasMixedPartialsOn.one_sub_sq`: closure under $g \mapsto 1 - g^2$.
* `Papers.arxiv_2509_14451.hasMixedPartialsOnOpen_comp_coord`: coordinatewise chain rule for
  `mixedPartial` and `HasMixedPartialsOnOpen`.
-/

namespace Papers.arxiv_2509_14451

public section

open MeasureTheory Finset Filter Topology

/-! ### Open boxes, face embeddings, and face integrals -/

/-- Open hyperrectangle $\prod_{j=0}^{d-1} (u_j, v_j) \subseteq \mathbb{R}^d$. -/
def openHyperrect {d : ℕ} (u v : Fin d → ℝ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun j ↦ Set.Ioo (u j) (v j)

/-- Embeds a point `y : r → ℝ` on the coordinate face indexed by `r ⊆ Fin d` into `Fin d → ℝ`,
setting coordinates outside `r` to the upper corner `b j`. -/
def faceEmbed {d : ℕ} (b : Fin d → ℝ) (r : Finset (Fin d)) (y : r → ℝ) : Fin d → ℝ :=
  fun j ↦ if hj : j ∈ r then y ⟨j, hj⟩ else b j

/-- The coordinate face box $\prod_{j \in r} [a_j, b_j] \subseteq \mathbb{R}^r$. -/
def faceBox {d : ℕ} (a b : Fin d → ℝ) (r : Finset (Fin d)) : Set (r → ℝ) :=
  Set.univ.pi fun j : r ↦ Set.Icc (a j.1) (b j.1)

/-- The Lebesgue integral over the face $V_r = \prod_{j \in r} [a_j, b_j]$ with coordinates outside
`r` pinned to `b`. -/
noncomputable def faceIntegral {d : ℕ} (a b : Fin d → ℝ) (r : Finset (Fin d))
    (f : (Fin d → ℝ) → ℝ) : ℝ :=
  ∫ y : r → ℝ in faceBox a b r, f (faceEmbed b r y)

/-- Membership characterization for `openHyperrect`. -/
theorem mem_openHyperrect_iff {d : ℕ} {u v x : Fin d → ℝ} :
    x ∈ openHyperrect u v ↔ ∀ j : Fin d, x j ∈ Set.Ioo (u j) (v j) := by
  simp only [openHyperrect, Set.mem_univ_pi]

/-- Membership characterization for `faceBox`. -/
theorem mem_faceBox_iff {d : ℕ} {a b : Fin d → ℝ} {r : Finset (Fin d)} {y : r → ℝ} :
    y ∈ faceBox a b r ↔ ∀ j : r, y j ∈ Set.Icc (a j.1) (b j.1) := by
  simp only [faceBox, Set.mem_univ_pi]

/-- Evaluation of `faceEmbed` on a coordinate in `r`. -/
theorem faceEmbed_apply_mem {d : ℕ} (b : Fin d → ℝ) {r : Finset (Fin d)} (y : r → ℝ)
    {j : Fin d} (hj : j ∈ r) :
    faceEmbed b r y j = y ⟨j, hj⟩ := by
  simp only [faceEmbed, hj, ↓reduceDIte]

/-- Evaluation of `faceEmbed` on a coordinate outside `r`. -/
theorem faceEmbed_apply_notMem {d : ℕ} (b : Fin d → ℝ) {r : Finset (Fin d)} (y : r → ℝ)
    {j : Fin d} (hj : j ∉ r) :
    faceEmbed b r y j = b j := by
  simp only [faceEmbed, hj, ↓reduceDIte]

/-- Every closed hyperrectangle lies inside its `δ`-enlarged open hyperrectangle for `0 < δ`. -/
theorem hyperrect_subset_openHyperrect {d : ℕ} {a b : Fin d → ℝ} {δ : ℝ} (hδ : 0 < δ) :
    hyperrect a b ⊆ openHyperrect (fun j ↦ a j - δ) (fun j ↦ b j + δ) := by
  intro x hx
  rw [mem_hyperrect_iff] at hx
  rw [mem_openHyperrect_iff]
  intro j
  exact ⟨by linarith [(hx j).1], by linarith [(hx j).2]⟩

/-- Finite sums of integrable functions on a set are integrable on that set. -/
theorem integrableOn_finset_sum {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} {ι : Type*} (t : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ t, IntegrableOn (f i) s μ) :
    IntegrableOn (fun a ↦ ∑ i ∈ t, f i a) s μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    have h1 := hf i (Finset.mem_insert_self i t)
    have h2 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    exact (h1.add h2).congr (Filter.Eventually.of_forall fun a ↦ by simp [Finset.sum_insert hi])

/-- Finite sums of continuous-on functions are continuous on that set. -/
theorem continuousOn_finset_sum' {α ι : Type*} [TopologicalSpace α] {s : Set α}
    (t : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ t, ContinuousOn (f i) s) :
    ContinuousOn (fun a ↦ ∑ i ∈ t, f i a) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert i t hi ih =>
    have h1 := hf i (Finset.mem_insert_self i t)
    have h2 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    exact (h1.add h2).congr fun a _ ↦ by simp [Finset.sum_insert hi]

/-- Finite products of continuous-on functions are continuous on that set. -/
theorem continuousOn_finset_prod' {α ι : Type*} [TopologicalSpace α] {s : Set α}
    (t : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ t, ContinuousOn (f i) s) :
    ContinuousOn (fun a ↦ ∏ i ∈ t, f i a) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert i t hi ih =>
    have h1 := hf i (Finset.mem_insert_self i t)
    have h2 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    exact (h1.mul h2).congr fun a _ ↦ by simp [Finset.prod_insert hi]

/-- Every face box is Borel measurable. -/
@[measurability]
theorem faceBox_measurable {d : ℕ} (a b : Fin d → ℝ) (r : Finset (Fin d)) :
    MeasurableSet (faceBox a b r) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

/-- Every face box is compact. -/
theorem faceBox_compact {d : ℕ} (a b : Fin d → ℝ) (r : Finset (Fin d)) :
    IsCompact (faceBox a b r) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- The face embedding map is continuous. -/
theorem continuous_faceEmbed {d : ℕ} (b : Fin d → ℝ) (r : Finset (Fin d)) :
    Continuous (faceEmbed b r) := by
  refine continuous_pi fun j ↦ ?_
  by_cases hj : j ∈ r
  · simpa [faceEmbed, hj] using (continuous_apply (⟨j, hj⟩ : r))
  · simpa [faceEmbed, hj] using continuous_const

/-- `faceEmbed` maps `faceBox a b r` into `hyperrect a b`. -/
theorem faceEmbed_mem_hyperrect {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ j, a j ≤ b j)
    {r : Finset (Fin d)} {y : r → ℝ} (hy : y ∈ faceBox a b r) :
    faceEmbed b r y ∈ hyperrect a b := by
  rw [mem_hyperrect_iff]
  intro j
  by_cases hj : j ∈ r
  · simp only [faceEmbed, hj, ↓reduceDIte]
    exact hy ⟨j, hj⟩ (Set.mem_univ _)
  · simp only [faceEmbed, hj, ↓reduceDIte]
    exact ⟨hab j, le_rfl⟩

/-- Integral expression for `faceIntegral`. -/
theorem faceIntegral_eq_setIntegral {d : ℕ} (a b : Fin d → ℝ) (r : Finset (Fin d))
    (f : (Fin d → ℝ) → ℝ) :
    faceIntegral a b r f = ∫ y : r → ℝ in faceBox a b r, f (faceEmbed b r y) := by
  unfold faceIntegral; rfl

/-- The face integral over the empty coordinate set evaluates `f` at the upper corner `b`. -/
theorem faceIntegral_empty {d : ℕ} (a b : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) :
    faceIntegral a b ∅ f = f b := by
  unfold faceIntegral faceBox
  have huniv : (Set.univ.pi fun j : (∅ : Finset (Fin d)) ↦ Set.Icc (a j.1) (b j.1)) =
      Set.univ := by
    ext y; simp
  rw [huniv, Measure.restrict_univ]
  have hconst : (fun y : (∅ : Finset (Fin d)) → ℝ ↦ f (faceEmbed b ∅ y)) = fun _ ↦ f b :=
    funext fun y ↦ congrArg f (funext fun j ↦ by simp [faceEmbed])
  rw [hconst, MeasureTheory.integral_const, smul_eq_mul]
  have hvol : (volume : Measure ((∅ : Finset (Fin d)) → ℝ)).real Set.univ = 1 := by
    rw [Measure.real,
      show (Set.univ : Set ((∅ : Finset (Fin d)) → ℝ)) = Set.univ.pi (fun _ ↦ Set.univ)
        from by ext; simp]
    change ((Measure.pi fun _ : (∅ : Finset (Fin d)) ↦ (volume : Measure ℝ))
      (Set.univ.pi fun _ ↦ Set.univ)).toReal = 1
    rw [Measure.pi_pi]
    simp
  rw [hvol, one_mul]

/-- Any face integral in dimension `0` equals `f Fin.elim0`. -/
theorem faceIntegral_fin0 (a b : Fin 0 → ℝ) (r : Finset (Fin 0))
    (f : (Fin 0 → ℝ) → ℝ) :
    faceIntegral a b r f = f Fin.elim0 := by
  have hr : r = ∅ := Finset.eq_empty_of_isEmpty r
  subst hr
  rw [faceIntegral_empty]
  congr 1
  exact Subsingleton.elim _ _

/-- Splitting a face integral in dimension `d + 1` when coordinate `0` is not in `r`. -/
theorem faceIntegral_succ_of_notMem {d : ℕ} (a b : Fin (d + 1) → ℝ)
    {r : Finset (Fin (d + 1))} (h0 : (0 : Fin (d + 1)) ∉ r)
    (f : (Fin (d + 1) → ℝ) → ℝ) :
    faceIntegral a b r f =
      faceIntegral (fun j ↦ a j.succ) (fun j ↦ b j.succ)
        (r.preimage Fin.succ (Fin.succ_injective d).injOn)
        (fun x' ↦ f (Fin.cons (b 0) x')) := by
  let r' : Finset (Fin d) := r.preimage Fin.succ (Fin.succ_injective d).injOn
  let eIdx : r' ≃ r :=
    { toFun := fun j ↦ ⟨j.1.succ, Finset.mem_preimage.mp j.2⟩
      invFun := fun i ↦
        ⟨i.1.pred (fun hi ↦ h0 (hi ▸ i.2)),
          Finset.mem_preimage.mpr (by simp [Fin.succ_pred])⟩
      left_inv := fun j ↦ by ext; simp
      right_inv := fun i ↦ by ext; simp }
  let e := MeasurableEquiv.piCongrLeft (fun _ : r ↦ ℝ) eIdx
  have hmp : MeasurePreserving e volume volume :=
    MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : r ↦ ℝ) eIdx
  have he_apply : ∀ (y' : r' → ℝ) (j : r'), (e y') (eIdx j) = y' j := fun y' j ↦ by
    change Equiv.piCongrLeft (fun _ : r ↦ ℝ) eIdx y' (eIdx j) = y' j
    exact Equiv.piCongrLeft_apply_apply (fun _ : r ↦ ℝ) eIdx y' j
  have hpre : e ⁻¹' faceBox a b r =
      faceBox (fun j ↦ a j.succ) (fun j ↦ b j.succ) r' := by
    ext y'
    simp only [Set.mem_preimage, faceBox, Set.mem_univ_pi]
    constructor
    · intro h j
      have hj := h (eIdx j)
      rw [he_apply y' j] at hj
      exact hj
    · intro h i
      have hi := h (eIdx.symm i)
      have heq : (e y') i = y' (eIdx.symm i) := by
        have := he_apply y' (eIdx.symm i)
        simpa using this
      rw [heq]
      have hval : (eIdx.symm i).1.succ = i.1 := by simp [eIdx]
      simpa [hval] using hi
  have hmap := hmp.setIntegral_preimage_emb e.measurableEmbedding
    (fun y ↦ f (faceEmbed b r y)) (faceBox a b r)
  rw [hpre] at hmap
  rw [faceIntegral, ← hmap, faceIntegral]
  refine MeasureTheory.setIntegral_congr_fun (faceBox_measurable _ _ _) fun y' _ ↦ ?_
  congr 1
  ext j
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · simp [faceEmbed, h0]
  · by_cases hi : i ∈ r'
    · have his : i.succ ∈ r := Finset.mem_preimage.mp hi
      simp only [faceEmbed, his, ↓reduceDIte, Fin.cons_succ]
      simp only [show i ∈ r.preimage Fin.succ (Fin.succ_injective d).injOn from hi, ↓reduceDIte]
      exact he_apply y' ⟨i, hi⟩
    · have his : i.succ ∉ r := fun hmem ↦ hi (Finset.mem_preimage.mpr hmem)
      simp only [faceEmbed, his, ↓reduceDIte, Fin.cons_succ]
      simp only [show i ∉ r.preimage Fin.succ (Fin.succ_injective d).injOn from hi, ↓reduceDIte]

/-- Fubini splitting of a face integral in dimension `d + 1` when coordinate `0` lies in `r`. -/
theorem faceIntegral_succ_of_mem {d : ℕ} (a b : Fin (d + 1) → ℝ)
    {r : Finset (Fin (d + 1))} (h0 : (0 : Fin (d + 1)) ∈ r)
    {f : (Fin (d + 1) → ℝ) → ℝ}
    (hf : IntegrableOn (fun y : r → ℝ ↦ f (faceEmbed b r y)) (faceBox a b r)) :
    faceIntegral a b r f =
      ∫ t in Set.Icc (a 0) (b 0),
        faceIntegral (fun j ↦ a j.succ) (fun j ↦ b j.succ)
          (r.preimage Fin.succ (Fin.succ_injective d).injOn)
          (fun x' ↦ f (Fin.cons t x')) := by
  let r' : Finset (Fin d) := r.preimage Fin.succ (Fin.succ_injective d).injOn
  let p : r → Prop := fun i ↦ i.1 = 0
  let e1 := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : r ↦ ℝ) p
  have hmp1 : MeasurePreserving e1 volume (volume.prod volume) :=
    MeasureTheory.volume_preserving_piEquivPiSubtypeProd (fun _ : r ↦ ℝ) p
  let e0Idx : Unit ≃ {i : r // p i} :=
    { toFun := fun _ ↦ ⟨⟨0, h0⟩, rfl⟩
      invFun := fun _ ↦ ()
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨i, hi⟩, hpi⟩ ↦ by
        apply Subtype.ext; apply Subtype.ext; exact hpi.symm }
  let eRestIdx : r' ≃ {i : r // ¬p i} :=
    { toFun := fun j ↦ ⟨⟨j.1.succ, Finset.mem_preimage.mp j.2⟩, Fin.succ_ne_zero j.1⟩
      invFun := fun i ↦
        ⟨i.1.1.pred i.2, Finset.mem_preimage.mpr (by simp [Fin.succ_pred])⟩
      left_inv := fun j ↦ by ext; simp
      right_inv := fun i ↦ by apply Subtype.ext; apply Subtype.ext; simp }
  let e0 : ({i : r // p i} → ℝ) ≃ᵐ ℝ :=
    (MeasurableEquiv.piCongrLeft (fun _ : {i : r // p i} ↦ ℝ) e0Idx).symm.trans
      (MeasurableEquiv.funUnique Unit ℝ)
  have hmp0 : MeasurePreserving e0 volume volume := by
    have h1 := (MeasureTheory.volume_measurePreserving_piCongrLeft
      (fun _ : {i : r // p i} ↦ ℝ) e0Idx).symm
    have h2 : MeasurePreserving (MeasurableEquiv.funUnique Unit ℝ) volume volume :=
      MeasureTheory.volume_preserving_funUnique Unit ℝ
    exact h2.comp h1
  let eRest : ({i : r // ¬p i} → ℝ) ≃ᵐ (r' → ℝ) :=
    (MeasurableEquiv.piCongrLeft (fun _ : {i : r // ¬p i} ↦ ℝ) eRestIdx).symm
  have hmpRest : MeasurePreserving eRest volume volume :=
    (MeasureTheory.volume_measurePreserving_piCongrLeft
      (fun _ : {i : r // ¬p i} ↦ ℝ) eRestIdx).symm
  let e : (r → ℝ) ≃ᵐ ℝ × (r' → ℝ) := e1.trans (e0.prodCongr eRest)
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    (hmp0.prod hmpRest).comp hmp1
  have he_fst : ∀ y : r → ℝ, (e y).1 = y ⟨0, h0⟩ := fun _ ↦ rfl
  have he_snd : ∀ (y : r → ℝ) (j : r'),
      (e y).2 j = y ⟨j.1.succ, Finset.mem_preimage.mp j.2⟩ := fun _ _ ↦ rfl
  have he_symm_eq : ∀ q : ℝ × (r' → ℝ),
      faceEmbed b r (e.symm q) =
        Fin.cons q.1 (faceEmbed (fun j ↦ b j.succ) r' q.2) := by
    intro q
    ext j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp only [faceEmbed, h0, ↓reduceDIte, Fin.cons_zero]
      have := he_fst (e.symm q)
      simpa using this.symm
    · by_cases hi : i ∈ r'
      · have his : i.succ ∈ r := Finset.mem_preimage.mp hi
        simp only [faceEmbed, his, hi, ↓reduceDIte, Fin.cons_succ]
        have := he_snd (e.symm q) ⟨i, hi⟩
        simpa using this.symm
      · have his : i.succ ∉ r := fun hmem ↦ hi (Finset.mem_preimage.mpr hmem)
        simp [faceEmbed, his, hi]
  let Sprod : Set (ℝ × (r' → ℝ)) :=
    Set.Icc (a 0) (b 0) ×ˢ faceBox (fun j ↦ a j.succ) (fun j ↦ b j.succ) r'
  have hpre : e ⁻¹' Sprod = faceBox a b r := by
    ext y
    simp only [Set.mem_preimage, Sprod, Set.mem_prod, faceBox, Set.mem_univ_pi]
    constructor
    · intro ⟨h0y, hrest⟩ i
      rcases Fin.eq_zero_or_eq_succ i.1 with hi0 | ⟨j, hj⟩
      · have hi_eq : i = ⟨0, h0⟩ := Subtype.ext hi0
        subst hi_eq
        simpa [he_fst] using h0y
      · have hjr' : j ∈ r' := Finset.mem_preimage.mpr (hj ▸ i.2)
        have hmem := hrest ⟨j, hjr'⟩
        have hval : (e y).2 ⟨j, hjr'⟩ = y i := by
          rw [he_snd]; congr 1; exact Subtype.ext hj.symm
        simpa [hval, hj] using hmem
    · intro hy
      refine ⟨by simpa [he_fst] using hy ⟨0, h0⟩, fun j ↦ ?_⟩
      simpa [he_snd] using hy ⟨j.1.succ, Finset.mem_preimage.mp j.2⟩
  have hint_prod : IntegrableOn (fun q : ℝ × (r' → ℝ) ↦ f (faceEmbed b r (e.symm q)))
      Sprod (volume.prod volume) := by
    have hcomp := (hmp.integrableOn_comp_preimage e.measurableEmbedding
      (f := fun q ↦ f (faceEmbed b r (e.symm q))) (s := Sprod)).mp
    rw [hpre] at hcomp
    exact hcomp (by simpa only [Function.comp_def, MeasurableEquiv.symm_apply_apply] using hf)
  have hmap := hmp.setIntegral_preimage_emb e.measurableEmbedding
    (fun q ↦ f (faceEmbed b r (e.symm q))) Sprod
  rw [hpre] at hmap
  have hlhs : faceIntegral a b r f =
      ∫ q in Sprod, f (faceEmbed b r (e.symm q)) ∂(volume.prod volume) := by
    rw [faceIntegral, ← hmap]
    refine MeasureTheory.setIntegral_congr_fun (faceBox_measurable a b r) fun y _ ↦ ?_
    simp
  rw [hlhs, MeasureTheory.setIntegral_prod _ hint_prod]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
  rw [faceIntegral]
  refine MeasureTheory.setIntegral_congr_fun (faceBox_measurable _ _ _) fun y' _ ↦ ?_
  rw [he_symm_eq]

/-- Integrability of the `t₀`-slice face integral when `0 ∈ r`. -/
theorem integrableOn_faceIntegral_succ_of_mem {d : ℕ} (a b : Fin (d + 1) → ℝ)
    {r : Finset (Fin (d + 1))} (h0 : (0 : Fin (d + 1)) ∈ r)
    {f : (Fin (d + 1) → ℝ) → ℝ}
    (hf : IntegrableOn (fun y : r → ℝ ↦ f (faceEmbed b r y)) (faceBox a b r)) :
    IntegrableOn
      (fun t ↦
        faceIntegral (fun j ↦ a j.succ) (fun j ↦ b j.succ)
          (r.preimage Fin.succ (Fin.succ_injective d).injOn)
          (fun x' ↦ f (Fin.cons t x')))
      (Set.Icc (a 0) (b 0)) := by
  let r' : Finset (Fin d) := r.preimage Fin.succ (Fin.succ_injective d).injOn
  let p : r → Prop := fun i ↦ i.1 = 0
  let e1 := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : r ↦ ℝ) p
  have hmp1 := MeasureTheory.volume_preserving_piEquivPiSubtypeProd (fun _ : r ↦ ℝ) p
  let e0Idx : Unit ≃ {i : r // p i} :=
    { toFun := fun _ ↦ ⟨⟨0, h0⟩, rfl⟩
      invFun := fun _ ↦ ()
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨i, hi⟩, hpi⟩ ↦ by
        apply Subtype.ext; apply Subtype.ext; exact hpi.symm }
  let eRestIdx : r' ≃ {i : r // ¬p i} :=
    { toFun := fun j ↦ ⟨⟨j.1.succ, Finset.mem_preimage.mp j.2⟩, Fin.succ_ne_zero j.1⟩
      invFun := fun i ↦
        ⟨i.1.1.pred i.2, Finset.mem_preimage.mpr (by simp [Fin.succ_pred])⟩
      left_inv := fun j ↦ by ext; simp
      right_inv := fun i ↦ by apply Subtype.ext; apply Subtype.ext; simp }
  let e0 : ({i : r // p i} → ℝ) ≃ᵐ ℝ :=
    (MeasurableEquiv.piCongrLeft (fun _ : {i : r // p i} ↦ ℝ) e0Idx).symm.trans
      (MeasurableEquiv.funUnique Unit ℝ)
  have hmp0 : MeasurePreserving e0 volume volume := by
    have h1 := (MeasureTheory.volume_measurePreserving_piCongrLeft
      (fun _ : {i : r // p i} ↦ ℝ) e0Idx).symm
    have h2 : MeasurePreserving (MeasurableEquiv.funUnique Unit ℝ) volume volume :=
      MeasureTheory.volume_preserving_funUnique Unit ℝ
    exact h2.comp h1
  let eRest : ({i : r // ¬p i} → ℝ) ≃ᵐ (r' → ℝ) :=
    (MeasurableEquiv.piCongrLeft (fun _ : {i : r // ¬p i} ↦ ℝ) eRestIdx).symm
  have hmpRest : MeasurePreserving eRest volume volume :=
    (MeasureTheory.volume_measurePreserving_piCongrLeft _ eRestIdx).symm
  let e : (r → ℝ) ≃ᵐ ℝ × (r' → ℝ) := e1.trans (e0.prodCongr eRest)
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    (hmp0.prod hmpRest).comp hmp1
  have he_fst : ∀ y : r → ℝ, (e y).1 = y ⟨0, h0⟩ := fun _ ↦ rfl
  have he_snd : ∀ (y : r → ℝ) (j : r'),
      (e y).2 j = y ⟨j.1.succ, Finset.mem_preimage.mp j.2⟩ := fun _ _ ↦ rfl
  have he_symm_eq : ∀ q : ℝ × (r' → ℝ),
      faceEmbed b r (e.symm q) =
        Fin.cons q.1 (faceEmbed (fun j ↦ b j.succ) r' q.2) := by
    intro q; ext j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp only [faceEmbed, h0, ↓reduceDIte, Fin.cons_zero]
      simpa using (he_fst (e.symm q)).symm
    · by_cases hi : i ∈ r'
      · have his : i.succ ∈ r := Finset.mem_preimage.mp hi
        simp only [faceEmbed, his, hi, ↓reduceDIte, Fin.cons_succ]
        simpa using (he_snd (e.symm q) ⟨i, hi⟩).symm
      · have his : i.succ ∉ r := fun hmem ↦ hi (Finset.mem_preimage.mpr hmem)
        simp [faceEmbed, his, hi]
  let Sprod : Set (ℝ × (r' → ℝ)) :=
    Set.Icc (a 0) (b 0) ×ˢ faceBox (fun j ↦ a j.succ) (fun j ↦ b j.succ) r'
  have hpre : e ⁻¹' Sprod = faceBox a b r := by
    ext y
    simp only [Set.mem_preimage, Sprod, Set.mem_prod, faceBox, Set.mem_univ_pi]
    constructor
    · intro ⟨h0y, hrest⟩ i
      rcases Fin.eq_zero_or_eq_succ i.1 with hi0 | ⟨j, hj⟩
      · have hi_eq : i = ⟨0, h0⟩ := Subtype.ext hi0
        subst hi_eq; simpa [he_fst] using h0y
      · have hjr' : j ∈ r' := Finset.mem_preimage.mpr (hj ▸ i.2)
        have hmem := hrest ⟨j, hjr'⟩
        have hval : (e y).2 ⟨j, hjr'⟩ = y i := by
          rw [he_snd]; congr 1; exact Subtype.ext hj.symm
        simpa [hval, hj] using hmem
    · intro hy
      refine ⟨by simpa [he_fst] using hy ⟨0, h0⟩, fun j ↦ ?_⟩
      simpa [he_snd] using hy ⟨j.1.succ, Finset.mem_preimage.mp j.2⟩
  have hint_prod : IntegrableOn (fun q : ℝ × (r' → ℝ) ↦ f (faceEmbed b r (e.symm q)))
      Sprod (volume.prod volume) := by
    have hcomp := (hmp.integrableOn_comp_preimage e.measurableEmbedding
      (f := fun q ↦ f (faceEmbed b r (e.symm q))) (s := Sprod)).mp
    rw [hpre] at hcomp
    exact hcomp (by simpa only [Function.comp_def, MeasurableEquiv.symm_apply_apply] using hf)
  have hint_prod' : Integrable (fun q : ℝ × (r' → ℝ) ↦ f (faceEmbed b r (e.symm q)))
      ((volume.restrict (Set.Icc (a 0) (b 0))).prod
        (volume.restrict (faceBox (fun j ↦ a j.succ) (fun j ↦ b j.succ) r'))) := by
    simpa only [IntegrableOn, Sprod, ← Measure.prod_restrict] using hint_prod
  refine hint_prod'.integral_prod_left.congr (Filter.Eventually.of_forall fun t ↦ ?_)
  unfold faceIntegral
  refine MeasureTheory.setIntegral_congr_fun (faceBox_measurable _ _ _) fun y' _ ↦ ?_
  rw [he_symm_eq]

/-- Congruence for `faceIntegral` on `hyperrect a b`. -/
theorem faceIntegral_congr {d : ℕ} {a b : Fin d → ℝ} {r : Finset (Fin d)}
    {f g : (Fin d → ℝ) → ℝ} (hab : ∀ j, a j ≤ b j)
    (hfg : ∀ x ∈ hyperrect a b, f x = g x) :
    faceIntegral a b r f = faceIntegral a b r g := by
  unfold faceIntegral
  refine MeasureTheory.setIntegral_congr_fun (faceBox_measurable a b r) fun y hy ↦ ?_
  exact hfg _ (faceEmbed_mem_hyperrect hab hy)

/-- Nonnegativity of `faceIntegral` for nonnegative integrands. -/
theorem faceIntegral_nonneg {d : ℕ} (a b : Fin d → ℝ) (r : Finset (Fin d))
    {f : (Fin d → ℝ) → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ faceIntegral a b r f :=
  MeasureTheory.setIntegral_nonneg (faceBox_measurable a b r) fun _ _ ↦ hf _

/-- Fubini splitting of a continuous integral over a `(d + 1)`-dimensional hyperrectangle. -/
theorem setIntegral_hyperrect_succ_of_cont {d : ℕ} (a b : Fin (d + 1) → ℝ)
    {h : (Fin (d + 1) → ℝ) → ℝ} (hcont : ContinuousOn h (hyperrect a b)) :
    ∫ x in hyperrect a b, h x =
      ∫ t in Set.Icc (a 0) (b 0),
        ∫ x' in hyperrect (fun j : Fin d ↦ a j.succ) (fun j : Fin d ↦ b j.succ),
          h (Fin.cons t x') := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0
  have hpre : e ⁻¹' (Set.Icc (a 0) (b 0) ×ˢ
      hyperrect (fun j : Fin d ↦ a j.succ) (fun j : Fin d ↦ b j.succ)) = hyperrect a b := by
    ext x
    simp only [Set.mem_preimage, Set.mem_prod, mem_hyperrect_iff, e,
      MeasurableEquiv.piFinSuccAbove_apply]
    constructor
    · intro ⟨h0, hrest⟩ j; exact Fin.cases h0 hrest j
    · intro hx; exact ⟨hx 0, fun j ↦ hx j.succ⟩
  have hcomp : ∫ p in Set.Icc (a 0) (b 0) ×ˢ
      hyperrect (fun j : Fin d ↦ a j.succ) (fun j : Fin d ↦ b j.succ),
        h (e.symm p) ∂(volume.prod volume) =
      ∫ x in hyperrect a b, h x := by
    have hmap := hmp.setIntegral_preimage_emb e.measurableEmbedding (fun p ↦ h (e.symm p))
      (Set.Icc (a 0) (b 0) ×ˢ hyperrect (fun j : Fin d ↦ a j.succ) (fun j : Fin d ↦ b j.succ))
    rw [hpre] at hmap
    simpa only [MeasurableEquiv.symm_apply_apply] using hmap.symm
  rw [← hcomp]
  have hcont_prod : ContinuousOn (fun p : ℝ × (Fin d → ℝ) ↦ h (e.symm p))
      (Set.Icc (a 0) (b 0) ×ˢ
        hyperrect (fun j : Fin d ↦ a j.succ) (fun j : Fin d ↦ b j.succ)) := by
    have hsymm_eq : ∀ p : ℝ × (Fin d → ℝ), e.symm p = Fin.cons p.1 p.2 := fun p ↦
      MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons p.1 p.2
    have hcont_cons : Continuous (fun p : ℝ × (Fin d → ℝ) ↦ e.symm p) := by
      have : (fun p : ℝ × (Fin d → ℝ) ↦ e.symm p) = fun p ↦ Fin.cons p.1 p.2 := funext hsymm_eq
      rw [this]
      refine continuous_pi fun j ↦ ?_
      exact Fin.cases continuous_fst (fun i ↦ (continuous_apply i).comp continuous_snd) j
    refine hcont.comp hcont_cons.continuousOn fun p hp ↦ ?_
    rw [hsymm_eq, mem_hyperrect_iff]
    exact fun j ↦ Fin.cases hp.1 (fun i ↦ (mem_hyperrect_iff.mp hp.2) i) j
  have hint_prod : IntegrableOn (fun p : ℝ × (Fin d → ℝ) ↦ h (e.symm p))
      (Set.Icc (a 0) (b 0) ×ˢ
        hyperrect (fun j : Fin d ↦ a j.succ) (fun j : Fin d ↦ b j.succ))
      (volume.prod volume) :=
    hcont_prod.integrableOn_compact (isCompact_Icc.prod (isCompact_hyperrect _ _))
  rw [MeasureTheory.setIntegral_prod _ hint_prod]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
  refine MeasureTheory.setIntegral_congr_fun (measurableSet_hyperrect _ _) fun x' _ ↦ ?_
  rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]

/-! ### Mixed partial derivatives and $C^{1,\dots,1}(V)$ -/

/-- Mixed partial derivative $\frac{\partial^{|r|} h}{\partial \mathbf{x}_r}$ of order at most $1$
in each coordinate, defined recursively on the dimension `d` (`main.tex:281, 286`). -/
noncomputable def mixedPartial : ∀ {d : ℕ}, Finset (Fin d) → ((Fin d → ℝ) → ℝ) → (Fin d → ℝ) → ℝ
  | 0, _, h, x => h x
  | d + 1, r, h, x =>
    let r' : Finset (Fin d) := r.preimage Fin.succ (Fin.succ_injective d).injOn
    if (0 : Fin (d + 1)) ∈ r then
      mixedPartial r' (fun x' ↦ deriv (fun t ↦ h (Fin.cons t x')) (x 0)) (fun j ↦ x j.succ)
    else
      mixedPartial r' (fun x' ↦ h (Fin.cons (x 0) x')) (fun j ↦ x j.succ)

/-- In dimension `0`, `mixedPartial` evaluates `h`. -/
theorem mixedPartial_zero (r : Finset (Fin 0)) (h : (Fin 0 → ℝ) → ℝ) (x : Fin 0 → ℝ) :
    mixedPartial r h x = h x := by
  unfold mixedPartial; rfl

/-- Reduction of `mixedPartial` in dimension `d + 1` when `0 ∈ r`. -/
theorem mixedPartial_succ_of_mem {d : ℕ} {r : Finset (Fin (d + 1))}
    (h0 : (0 : Fin (d + 1)) ∈ r) (h : (Fin (d + 1) → ℝ) → ℝ) (x : Fin (d + 1) → ℝ) :
    mixedPartial r h x =
      mixedPartial (r.preimage Fin.succ (Fin.succ_injective d).injOn)
        (fun x' ↦ deriv (fun t ↦ h (Fin.cons t x')) (x 0)) (fun j ↦ x j.succ) := by
  simp only [mixedPartial, h0, ↓reduceIte]

/-- Reduction of `mixedPartial` in dimension `d + 1` when `0 ∉ r`. -/
theorem mixedPartial_succ_of_notMem {d : ℕ} {r : Finset (Fin (d + 1))}
    (h0 : (0 : Fin (d + 1)) ∉ r) (h : (Fin (d + 1) → ℝ) → ℝ) (x : Fin (d + 1) → ℝ) :
    mixedPartial r h x =
      mixedPartial (r.preimage Fin.succ (Fin.succ_injective d).injOn)
        (fun x' ↦ h (Fin.cons (x 0) x')) (fun j ↦ x j.succ) := by
  simp only [mixedPartial, h0, ↓reduceIte]

/-- The mixed partial with respect to the empty coordinate set is the function itself. -/
theorem mixedPartial_empty : ∀ {d : ℕ} (h : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ),
    mixedPartial ∅ h x = h x
  | 0, _, _ => rfl
  | d + 1, h, x => by
    simp only [mixedPartial, Finset.notMem_empty, ↓reduceIte, Finset.preimage_empty]
    rw [mixedPartial_empty]
    congr 1
    exact Fin.cons_self_tail x

private lemma mixedPartial_congr_open : ∀ {d : ℕ} (r : Finset (Fin d)) {u v : Fin d → ℝ}
    {h₁ h₂ : (Fin d → ℝ) → ℝ},
    (∀ x ∈ openHyperrect u v, h₁ x = h₂ x) →
    ∀ x ∈ openHyperrect u v, mixedPartial r h₁ x = mixedPartial r h₂ x
  | 0, _, _, _, _, _, heq, x, hx => heq x hx
  | d + 1, r, u, v, h₁, h₂, heq, x, hx => by
    have hx0 : x 0 ∈ Set.Ioo (u 0) (v 0) := (mem_openHyperrect_iff.mp hx) 0
    have hx' : (fun j : Fin d ↦ x j.succ) ∈
        openHyperrect (fun j ↦ u j.succ) (fun j ↦ v j.succ) := by
      rw [mem_openHyperrect_iff]; intro j; exact (mem_openHyperrect_iff.mp hx) j.succ
    simp only [mixedPartial]
    split_ifs
    · refine mixedPartial_congr_open _ (fun y' hy' ↦ ?_) _ hx'
      have hev : (fun t ↦ h₁ (Fin.cons t y')) =ᶠ[𝓝 (x 0)] fun t ↦ h₂ (Fin.cons t y') := by
        filter_upwards [Ioo_mem_nhds hx0.1 hx0.2] with t ht
        refine heq (Fin.cons t y') ?_
        rw [mem_openHyperrect_iff]
        exact fun j ↦ Fin.cases ht (fun i ↦ (mem_openHyperrect_iff.mp hy') i) j
      exact hev.deriv_eq
    · refine mixedPartial_congr_open _ (fun y' hy' ↦ ?_) _ hx'
      refine heq (Fin.cons (x 0) y') ?_
      rw [mem_openHyperrect_iff]
      exact fun j ↦ Fin.cases hx0 (fun i ↦ (mem_openHyperrect_iff.mp hy') i) j

/-- Every nonempty mixed partial of a constant function vanishes. -/
theorem mixedPartial_const : ∀ {d : ℕ} {r : Finset (Fin d)} (_hr : r.Nonempty) (c : ℝ)
    (x : Fin d → ℝ), mixedPartial r (fun _ ↦ c) x = 0
  | 0, r, hr, _, _ =>
    absurd (Finset.eq_empty_of_isEmpty r) (Finset.nonempty_iff_ne_empty.mp hr)
  | d + 1, r, hr, c, x => by
    simp only [mixedPartial]
    split_ifs with h0
    · have hzero : (fun x' : Fin d → ℝ ↦ deriv (fun _ : ℝ ↦ c) (x 0)) = fun _ ↦ 0 := by
        ext x'; simp
      rw [hzero]
      by_cases hr' : (r.preimage Fin.succ (Fin.succ_injective d).injOn).Nonempty
      · exact mixedPartial_const hr' 0 _
      · rw [Finset.not_nonempty_iff_eq_empty.mp hr', mixedPartial_empty]
    · have hr' : (r.preimage Fin.succ (Fin.succ_injective d).injOn).Nonempty := by
        obtain ⟨i, hi⟩ := hr
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · exact absurd hi h0
        · exact ⟨j, Finset.mem_preimage.mpr hi⟩
      exact mixedPartial_const hr' c _

private lemma mixedPartial_const_mul : ∀ {d : ℕ} (r : Finset (Fin d)) (c : ℝ)
    (h : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ),
    mixedPartial r (fun y ↦ c * h y) x = c * mixedPartial r h x
  | 0, _, _, _, _ => rfl
  | d + 1, r, c, h, x => by
    simp only [mixedPartial]
    split_ifs
    · have hder : (fun x' ↦ deriv (fun t ↦ c * h (Fin.cons t x')) (x 0)) =
          fun x' ↦ c * deriv (fun t ↦ h (Fin.cons t x')) (x 0) := by
        ext x'; exact deriv_const_mul_field c
      rw [hder]
      exact mixedPartial_const_mul _ c _ _
    · exact mixedPartial_const_mul _ c _ _

/-- Regularity predicate $C^{1,\dots,1}$ on an open hyperrectangle `openHyperrect u v`. -/
def HasMixedPartialsOnOpen : ∀ {d : ℕ}, (Fin d → ℝ) → (Fin d → ℝ) → ((Fin d → ℝ) → ℝ) → Prop
  | 0, _, _, _ => True
  | d + 1, u, v, h =>
    (∀ r : Finset (Fin (d + 1)), ContinuousOn (mixedPartial r h) (openHyperrect u v)) ∧
    (∀ x' ∈ openHyperrect (fun j ↦ u j.succ) (fun j ↦ v j.succ),
      ∀ t ∈ Set.Ioo (u 0) (v 0), DifferentiableAt ℝ (fun s ↦ h (Fin.cons s x')) t) ∧
    (∀ t ∈ Set.Ioo (u 0) (v 0),
      HasMixedPartialsOnOpen (fun j ↦ u j.succ) (fun j ↦ v j.succ) (fun x' ↦ h (Fin.cons t x'))) ∧
    (∀ t ∈ Set.Ioo (u 0) (v 0),
      HasMixedPartialsOnOpen (fun j ↦ u j.succ) (fun j ↦ v j.succ)
        (fun x' ↦ deriv (fun s ↦ h (Fin.cons s x')) t))

/-- Regularity class $C^{1,\dots,1}(V)$ on the closed hyperrectangle `hyperrect a b`: `h` has
continuous mixed partial derivatives of order at most $1$ in each coordinate on an open box
containing `hyperrect a b`. -/
def HasMixedPartialsOn {d : ℕ} (a b : Fin d → ℝ) (h : (Fin d → ℝ) → ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ HasMixedPartialsOnOpen (fun j ↦ a j - δ) (fun j ↦ b j + δ) h

/-- Unpacks the open-box witness from `HasMixedPartialsOn`. -/
theorem HasMixedPartialsOn.exists_open {d : ℕ} {a b : Fin d → ℝ} {h : (Fin d → ℝ) → ℝ}
    (hh : HasMixedPartialsOn a b h) :
    ∃ δ : ℝ, 0 < δ ∧ HasMixedPartialsOnOpen (fun j ↦ a j - δ) (fun j ↦ b j + δ) h :=
  hh

/-- Constructs `HasMixedPartialsOn` from an open-box witness. -/
theorem HasMixedPartialsOn.of_open {d : ℕ} {a b : Fin d → ℝ} {h : (Fin d → ℝ) → ℝ}
    {δ : ℝ} (hδ : 0 < δ)
    (hopen : HasMixedPartialsOnOpen (fun j ↦ a j - δ) (fun j ↦ b j + δ) h) :
    HasMixedPartialsOn a b h :=
  ⟨δ, hδ, hopen⟩

/-- Continuity of `mixedPartial r h` on `openHyperrect u v`. -/
theorem HasMixedPartialsOnOpen.continuousOn_mixedPartial :
    ∀ {d : ℕ} {u v : Fin d → ℝ} {h : (Fin d → ℝ) → ℝ}
      (_hh : HasMixedPartialsOnOpen u v h) (r : Finset (Fin d)),
      ContinuousOn (mixedPartial r h) (openHyperrect u v)
  | 0, _, _, h, _, _ => (continuous_of_discreteTopology (f := mixedPartial _ h)).continuousOn
  | _ + 1, _, _, _, hh, r => hh.1 r

/-- Continuity of `h` on `openHyperrect u v`. -/
theorem HasMixedPartialsOnOpen.continuousOn {d : ℕ} {u v : Fin d → ℝ}
    {h : (Fin d → ℝ) → ℝ} (hh : HasMixedPartialsOnOpen u v h) :
    ContinuousOn h (openHyperrect u v) := by
  have h0 := hh.continuousOn_mixedPartial ∅
  have heq : mixedPartial ∅ h = h := funext (mixedPartial_empty h)
  rwa [heq] at h0

/-- Differentiability along coordinate `0` from `HasMixedPartialsOnOpen`. -/
theorem HasMixedPartialsOnOpen.differentiableAt_zero {d : ℕ} {u v : Fin (d + 1) → ℝ}
    {h : (Fin (d + 1) → ℝ) → ℝ} (hh : HasMixedPartialsOnOpen u v h)
    {x' : Fin d → ℝ} (hx' : x' ∈ openHyperrect (fun j ↦ u j.succ) (fun j ↦ v j.succ))
    {t : ℝ} (ht : t ∈ Set.Ioo (u 0) (v 0)) :
    DifferentiableAt ℝ (fun s ↦ h (Fin.cons s x')) t :=
  hh.2.1 x' hx' t ht

/-- Coordinate-`0` value slice regularity from `HasMixedPartialsOnOpen`. -/
theorem HasMixedPartialsOnOpen.slice_val {d : ℕ} {u v : Fin (d + 1) → ℝ}
    {h : (Fin (d + 1) → ℝ) → ℝ} (hh : HasMixedPartialsOnOpen u v h)
    {t : ℝ} (ht : t ∈ Set.Ioo (u 0) (v 0)) :
    HasMixedPartialsOnOpen (fun j ↦ u j.succ) (fun j ↦ v j.succ) (fun x' ↦ h (Fin.cons t x')) :=
  hh.2.2.1 t ht

/-- Coordinate-`0` derivative slice regularity from `HasMixedPartialsOnOpen`. -/
theorem HasMixedPartialsOnOpen.slice_deriv {d : ℕ} {u v : Fin (d + 1) → ℝ}
    {h : (Fin (d + 1) → ℝ) → ℝ} (hh : HasMixedPartialsOnOpen u v h)
    {t : ℝ} (ht : t ∈ Set.Ioo (u 0) (v 0)) :
    HasMixedPartialsOnOpen (fun j ↦ u j.succ) (fun j ↦ v j.succ)
      (fun x' ↦ deriv (fun s ↦ h (Fin.cons s x')) t) :=
  hh.2.2.2 t ht

/-- Continuity of `mixedPartial r h` on `hyperrect a b`. -/
theorem HasMixedPartialsOn.continuousOn_mixedPartial {d : ℕ} {a b : Fin d → ℝ}
    {h : (Fin d → ℝ) → ℝ} (hh : HasMixedPartialsOn a b h) (r : Finset (Fin d)) :
    ContinuousOn (mixedPartial r h) (hyperrect a b) := by
  obtain ⟨δ, hδ, hopen⟩ := hh
  exact (hopen.continuousOn_mixedPartial r).mono (hyperrect_subset_openHyperrect hδ)

/-- Every function in `HasMixedPartialsOn a b` is continuous on `hyperrect a b`. -/
theorem HasMixedPartialsOn.continuousOn {d : ℕ} {a b : Fin d → ℝ}
    {h : (Fin d → ℝ) → ℝ} (hh : HasMixedPartialsOn a b h) :
    ContinuousOn h (hyperrect a b) := by
  have h0 := hh.continuousOn_mixedPartial ∅
  have heq : mixedPartial ∅ h = h := funext (mixedPartial_empty h)
  rwa [heq] at h0

private lemma HasMixedPartialsOnOpen.mono : ∀ {d : ℕ} {u₁ v₁ u₂ v₂ : Fin d → ℝ}
    {h : (Fin d → ℝ) → ℝ},
    (∀ j, u₁ j ≤ u₂ j) → (∀ j, v₂ j ≤ v₁ j) →
    HasMixedPartialsOnOpen u₁ v₁ h → HasMixedPartialsOnOpen u₂ v₂ h
  | 0, _, _, _, _, _, _, _, _ => trivial
  | d + 1, u₁, v₁, u₂, v₂, h, hu, hv, hh => by
    have hsub : openHyperrect u₂ v₂ ⊆ openHyperrect u₁ v₁ := by
      intro x hx
      rw [mem_openHyperrect_iff] at hx ⊢
      intro j
      exact ⟨lt_of_le_of_lt (hu j) (hx j).1, lt_of_lt_of_le (hx j).2 (hv j)⟩
    have hsub' : openHyperrect (fun j : Fin d ↦ u₂ j.succ) (fun j ↦ v₂ j.succ) ⊆
        openHyperrect (fun j : Fin d ↦ u₁ j.succ) (fun j ↦ v₁ j.succ) := by
      intro x hx
      rw [mem_openHyperrect_iff] at hx ⊢
      intro j
      exact ⟨lt_of_le_of_lt (hu j.succ) (hx j).1, lt_of_lt_of_le (hx j).2 (hv j.succ)⟩
    have hsub0 : Set.Ioo (u₂ 0) (v₂ 0) ⊆ Set.Ioo (u₁ 0) (v₁ 0) :=
      Set.Ioo_subset_Ioo (hu 0) (hv 0)
    exact ⟨fun r ↦ (hh.1 r).mono hsub,
      fun x' hx' t ht ↦ hh.2.1 x' (hsub' hx') t (hsub0 ht),
      fun t ht ↦ (hh.2.2.1 t (hsub0 ht)).mono (fun j ↦ hu j.succ) (fun j ↦ hv j.succ),
      fun t ht ↦ (hh.2.2.2 t (hsub0 ht)).mono (fun j ↦ hu j.succ) (fun j ↦ hv j.succ)⟩

private lemma HasMixedPartialsOnOpen.congr : ∀ {d : ℕ} {u v : Fin d → ℝ}
    {h₁ h₂ : (Fin d → ℝ) → ℝ},
    (∀ x ∈ openHyperrect u v, h₁ x = h₂ x) →
    HasMixedPartialsOnOpen u v h₁ → HasMixedPartialsOnOpen u v h₂
  | 0, _, _, _, _, _, _ => trivial
  | d + 1, u, v, h₁, h₂, heq, hh₁ => by
    refine ⟨fun r ↦ (hh₁.1 r).congr fun x hx ↦ (mixedPartial_congr_open r heq x hx).symm,
      fun x' hx' t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have hev : (fun s ↦ h₁ (Fin.cons s x')) =ᶠ[𝓝 t] fun s ↦ h₂ (Fin.cons s x') := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        refine heq (Fin.cons s x') ?_
        rw [mem_openHyperrect_iff]
        exact fun j ↦ Fin.cases hs (fun i ↦ (mem_openHyperrect_iff.mp hx') i) j
      exact (hev.differentiableAt_iff).mp (hh₁.2.1 x' hx' t ht)
    · refine (hh₁.2.2.1 t ht).congr fun x' hx' ↦ ?_
      refine heq (Fin.cons t x') ?_
      rw [mem_openHyperrect_iff]
      exact fun j ↦ Fin.cases ht (fun i ↦ (mem_openHyperrect_iff.mp hx') i) j
    · refine (hh₁.2.2.2 t ht).congr fun x' hx' ↦ ?_
      have hev : (fun s ↦ h₁ (Fin.cons s x')) =ᶠ[𝓝 t] fun s ↦ h₂ (Fin.cons s x') := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        refine heq (Fin.cons s x') ?_
        rw [mem_openHyperrect_iff]
        exact fun j ↦ Fin.cases hs (fun i ↦ (mem_openHyperrect_iff.mp hx') i) j
      exact hev.deriv_eq

private lemma HasMixedPartialsOnOpen.const : ∀ {d : ℕ} (u v : Fin d → ℝ) (c : ℝ),
    HasMixedPartialsOnOpen u v (fun _ ↦ c)
  | 0, _, _, _ => trivial
  | d + 1, u, v, c => by
    refine ⟨fun r ↦ ?_, fun _ _ _ _ ↦ differentiableAt_const c,
      fun _ _ ↦ HasMixedPartialsOnOpen.const _ _ c, fun t _ ↦ ?_⟩
    · by_cases hr : r.Nonempty
      · have : mixedPartial r (fun _ ↦ c) = fun _ ↦ 0 := funext (mixedPartial_const hr c)
        rw [this]; exact continuousOn_const
      · rw [Finset.not_nonempty_iff_eq_empty.mp hr]
        have : mixedPartial ∅ (fun _ : Fin (d + 1) → ℝ ↦ c) = fun _ ↦ c :=
          funext (mixedPartial_empty _)
        rw [this]; exact continuousOn_const
    · have : (fun _ : Fin d → ℝ ↦ deriv (fun _ : ℝ ↦ c) t) = fun _ ↦ 0 := by ext; simp
      rw [this]
      exact HasMixedPartialsOnOpen.const (fun j : Fin d ↦ u j.succ) (fun j : Fin d ↦ v j.succ) 0

private lemma HasMixedPartialsOnOpen.const_mul : ∀ {d : ℕ} {u v : Fin d → ℝ}
    {h : (Fin d → ℝ) → ℝ} (c : ℝ),
    HasMixedPartialsOnOpen u v h → HasMixedPartialsOnOpen u v (fun x ↦ c * h x)
  | 0, _, _, _, _, _ => trivial
  | d + 1, u, v, h, c, hh => by
    refine ⟨fun r ↦ ?_, fun x' hx' t ht ↦ (hh.2.1 x' hx' t ht).const_mul c,
      fun t ht ↦ (hh.2.2.1 t ht).const_mul c, fun t ht ↦ ?_⟩
    · have heq : mixedPartial r (fun x ↦ c * h x) = fun x ↦ c * mixedPartial r h x :=
        funext (mixedPartial_const_mul r c h)
      rw [heq]; exact (hh.1 r).const_mul c
    · have hder : (fun x' ↦ deriv (fun s ↦ c * h (Fin.cons s x')) t) =
          fun x' ↦ c * deriv (fun s ↦ h (Fin.cons s x')) t := by
        ext x'; exact deriv_const_mul_field c
      rw [hder]; exact (hh.2.2.2 t ht).const_mul c

private lemma mixedPartial_add_open : ∀ {d : ℕ} (r : Finset (Fin d)) {u v : Fin d → ℝ}
    {h₁ h₂ : (Fin d → ℝ) → ℝ},
    HasMixedPartialsOnOpen u v h₁ → HasMixedPartialsOnOpen u v h₂ →
    ∀ x ∈ openHyperrect u v,
      mixedPartial r (fun y ↦ h₁ y + h₂ y) x = mixedPartial r h₁ x + mixedPartial r h₂ x
  | 0, _, _, _, _, _, _, _, _, _ => rfl
  | d + 1, r, u, v, h₁, h₂, hh₁, hh₂, x, hx => by
    have hx0 : x 0 ∈ Set.Ioo (u 0) (v 0) := (mem_openHyperrect_iff.mp hx) 0
    have hx' : (fun j : Fin d ↦ x j.succ) ∈
        openHyperrect (fun j ↦ u j.succ) (fun j ↦ v j.succ) := by
      rw [mem_openHyperrect_iff]; intro j; exact (mem_openHyperrect_iff.mp hx) j.succ
    simp only [mixedPartial]
    split_ifs
    · have hder : ∀ y' ∈ openHyperrect (fun j : Fin d ↦ u j.succ) (fun j ↦ v j.succ),
          deriv (fun t ↦ h₁ (Fin.cons t y') + h₂ (Fin.cons t y')) (x 0) =
            deriv (fun t ↦ h₁ (Fin.cons t y')) (x 0) +
              deriv (fun t ↦ h₂ (Fin.cons t y')) (x 0) :=
        fun y' hy' ↦ deriv_add (hh₁.2.1 y' hy' (x 0) hx0) (hh₂.2.1 y' hy' (x 0) hx0)
      rw [mixedPartial_congr_open _ hder _ hx']
      exact mixedPartial_add_open _ (hh₁.2.2.2 (x 0) hx0) (hh₂.2.2.2 (x 0) hx0) _ hx'
    · exact mixedPartial_add_open _ (hh₁.2.2.1 (x 0) hx0) (hh₂.2.2.1 (x 0) hx0) _ hx'

private lemma HasMixedPartialsOnOpen.add : ∀ {d : ℕ} {u v : Fin d → ℝ}
    {h₁ h₂ : (Fin d → ℝ) → ℝ},
    HasMixedPartialsOnOpen u v h₁ → HasMixedPartialsOnOpen u v h₂ →
    HasMixedPartialsOnOpen u v (fun x ↦ h₁ x + h₂ x)
  | 0, _, _, _, _, _, _ => trivial
  | d + 1, u, v, h₁, h₂, hh₁, hh₂ => by
    refine ⟨fun r ↦ ?_,
      fun x' hx' t ht ↦ (hh₁.2.1 x' hx' t ht).add (hh₂.2.1 x' hx' t ht),
      fun t ht ↦ (hh₁.2.2.1 t ht).add (hh₂.2.2.1 t ht), fun t ht ↦ ?_⟩
    · exact ((hh₁.1 r).add (hh₂.1 r)).congr fun x hx ↦
        mixedPartial_add_open r hh₁ hh₂ x hx
    · refine ((hh₁.2.2.2 t ht).add (hh₂.2.2.2 t ht)).congr fun x' hx' ↦ ?_
      exact (deriv_add (hh₁.2.1 x' hx' t ht) (hh₂.2.1 x' hx' t ht)).symm

private lemma HasMixedPartialsOnOpen.sub {d : ℕ} {u v : Fin d → ℝ}
    {h₁ h₂ : (Fin d → ℝ) → ℝ}
    (hh₁ : HasMixedPartialsOnOpen u v h₁) (hh₂ : HasMixedPartialsOnOpen u v h₂) :
    HasMixedPartialsOnOpen u v (fun x ↦ h₁ x - h₂ x) := by
  have heq : (fun x ↦ h₁ x - h₂ x) = fun x ↦ h₁ x + (-1 : ℝ) * h₂ x := by ext x; ring
  rw [heq]
  exact hh₁.add (hh₂.const_mul (-1))

private lemma hasMixedPartialsOnOpen_mul_aux : ∀ {d : ℕ} {u v : Fin d → ℝ}
    {h₁ h₂ : (Fin d → ℝ) → ℝ},
    HasMixedPartialsOnOpen u v h₁ → HasMixedPartialsOnOpen u v h₂ →
    HasMixedPartialsOnOpen u v (fun x ↦ h₁ x * h₂ x) ∧
    (∀ r : Finset (Fin d), ∀ x ∈ openHyperrect u v,
      mixedPartial r (fun y ↦ h₁ y * h₂ y) x =
        ∑ s ∈ r.powerset, mixedPartial s h₁ x * mixedPartial (r \ s) h₂ x)
  | 0, _, _, h₁, h₂, _, _ => by
    refine ⟨trivial, fun r x _ ↦ ?_⟩
    have hr : r = ∅ := Finset.eq_empty_of_isEmpty r
    subst hr
    simp [mixedPartial]
  | d + 1, u, v, h₁, h₂, hh₁, hh₂ => by
    have hleib : ∀ r : Finset (Fin (d + 1)), ∀ x ∈ openHyperrect u v,
        mixedPartial r (fun y ↦ h₁ y * h₂ y) x =
          ∑ s ∈ r.powerset, mixedPartial s h₁ x * mixedPartial (r \ s) h₂ x := by
      intro r x hx
      have hx0 : x 0 ∈ Set.Ioo (u 0) (v 0) := (mem_openHyperrect_iff.mp hx) 0
      have hx' : (fun j : Fin d ↦ x j.succ) ∈
          openHyperrect (fun j ↦ u j.succ) (fun j ↦ v j.succ) := by
        rw [mem_openHyperrect_iff]; intro j; exact (mem_openHyperrect_iff.mp hx) j.succ
      let r' : Finset (Fin d) := r.preimage Fin.succ (Fin.succ_injective d).injOn
      by_cases h0 : (0 : Fin (d + 1)) ∈ r
      · simp only [mixedPartial, h0, ↓reduceIte]
        have hder : ∀ y' ∈ openHyperrect (fun j : Fin d ↦ u j.succ) (fun j ↦ v j.succ),
            deriv (fun t ↦ h₁ (Fin.cons t y') * h₂ (Fin.cons t y')) (x 0) =
              deriv (fun t ↦ h₁ (Fin.cons t y')) (x 0) * h₂ (Fin.cons (x 0) y') +
                h₁ (Fin.cons (x 0) y') * deriv (fun t ↦ h₂ (Fin.cons t y')) (x 0) :=
          fun y' hy' ↦ deriv_mul (hh₁.2.1 y' hy' (x 0) hx0) (hh₂.2.1 y' hy' (x 0) hx0)
        rw [mixedPartial_congr_open r' hder _ hx']
        have ih1 := hasMixedPartialsOnOpen_mul_aux (hh₁.2.2.2 (x 0) hx0) (hh₂.2.2.1 (x 0) hx0)
        have ih2 := hasMixedPartialsOnOpen_mul_aux (hh₁.2.2.1 (x 0) hx0) (hh₂.2.2.2 (x 0) hx0)
        rw [mixedPartial_add_open r' ih1.1 ih2.1 _ hx', ih1.2 r' _ hx', ih2.2 r' _ hx']
        rw [← Finset.sum_filter_add_sum_filter_not r.powerset (fun s ↦ (0 : Fin (d + 1)) ∈ s)]
        congr 1
        · symm
          refine Finset.sum_bij (fun s _ ↦ s.preimage Fin.succ (Fin.succ_injective d).injOn)
            ?_ ?_ ?_ ?_
          · intro s hs
            simp only [Finset.mem_filter, Finset.mem_powerset] at hs ⊢
            intro j hj; exact Finset.mem_preimage.mpr (hs.1 (Finset.mem_preimage.mp hj))
          · intro s₁ hs₁ s₂ hs₂ hpre
            simp only [Finset.mem_filter] at hs₁ hs₂
            ext i
            rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
            · exact ⟨fun _ ↦ hs₂.2, fun _ ↦ hs₁.2⟩
            · simpa [Finset.mem_preimage] using Finset.ext_iff.mp hpre j
          · intro s' hs'
            rw [Finset.mem_powerset] at hs'
            refine ⟨insert 0 (s'.map ⟨Fin.succ, Fin.succ_injective d⟩), ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert, true_or,
                and_true]
              intro i hi
              rcases Finset.mem_insert.mp hi with rfl | hi'
              · exact h0
              · rw [Finset.mem_map] at hi'; obtain ⟨j, hj, rfl⟩ := hi'
                exact Finset.mem_preimage.mp (hs' hj)
            · ext j; simp [Finset.mem_preimage, Fin.succ_ne_zero]
          · intro s hs
            simp only [Finset.mem_filter, Finset.mem_powerset] at hs
            have h0rs : (0 : Fin (d + 1)) ∉ r \ s := fun h ↦ (Finset.mem_sdiff.mp h).2 hs.2
            have hsdiff : (r \ s).preimage Fin.succ (Fin.succ_injective d).injOn =
                r' \ s.preimage Fin.succ (Fin.succ_injective d).injOn := by
              ext j; simp [r', Finset.mem_preimage, Finset.mem_sdiff]
            simp only [hs.2, h0rs, ↓reduceIte, hsdiff]
        · symm
          refine Finset.sum_bij (fun s _ ↦ s.preimage Fin.succ (Fin.succ_injective d).injOn)
            ?_ ?_ ?_ ?_
          · intro s hs
            simp only [Finset.mem_filter, Finset.mem_powerset] at hs ⊢
            intro j hj; exact Finset.mem_preimage.mpr (hs.1 (Finset.mem_preimage.mp hj))
          · intro s₁ hs₁ s₂ hs₂ hpre
            simp only [Finset.mem_filter] at hs₁ hs₂
            ext i
            rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
            · exact ⟨fun h ↦ absurd h hs₁.2, fun h ↦ absurd h hs₂.2⟩
            · simpa [Finset.mem_preimage] using Finset.ext_iff.mp hpre j
          · intro s' hs'
            rw [Finset.mem_powerset] at hs'
            refine ⟨s'.map ⟨Fin.succ, Fin.succ_injective d⟩, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_map]
              refine ⟨fun i hi ↦ ?_, ?_⟩
              · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
                exact Finset.mem_preimage.mp (hs' hj)
              · rintro ⟨j, _, hj0⟩; exact Fin.succ_ne_zero j hj0
            · ext j; simp [Finset.mem_preimage]
          · intro s hs
            simp only [Finset.mem_filter, Finset.mem_powerset] at hs
            have h0rs : (0 : Fin (d + 1)) ∈ r \ s := Finset.mem_sdiff.mpr ⟨h0, hs.2⟩
            have hsdiff : (r \ s).preimage Fin.succ (Fin.succ_injective d).injOn =
                r' \ s.preimage Fin.succ (Fin.succ_injective d).injOn := by
              ext j; simp [r', Finset.mem_preimage, Finset.mem_sdiff]
            simp only [hs.2, h0rs, ↓reduceIte, hsdiff]
      · simp only [mixedPartial, h0, ↓reduceIte]
        have ih := hasMixedPartialsOnOpen_mul_aux (hh₁.2.2.1 (x 0) hx0) (hh₂.2.2.1 (x 0) hx0)
        rw [ih.2 r' _ hx']
        symm
        refine Finset.sum_bij (fun s _ ↦ s.preimage Fin.succ (Fin.succ_injective d).injOn)
          ?_ ?_ ?_ ?_
        · intro s hs
          rw [Finset.mem_powerset] at hs ⊢
          intro j hj; exact Finset.mem_preimage.mpr (hs (Finset.mem_preimage.mp hj))
        · intro s₁ hs₁ s₂ hs₂ hpre
          rw [Finset.mem_powerset] at hs₁ hs₂
          ext i
          rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
          · exact ⟨fun h ↦ absurd (hs₁ h) h0, fun h ↦ absurd (hs₂ h) h0⟩
          · simpa [Finset.mem_preimage] using Finset.ext_iff.mp hpre j
        · intro s' hs'
          rw [Finset.mem_powerset] at hs'
          refine ⟨s'.map ⟨Fin.succ, Fin.succ_injective d⟩, ?_, ?_⟩
          · rw [Finset.mem_powerset]
            intro i hi
            obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
            exact Finset.mem_preimage.mp (hs' hj)
          · ext j; simp [Finset.mem_preimage]
        · intro s hs
          rw [Finset.mem_powerset] at hs
          have h0s : (0 : Fin (d + 1)) ∉ s := fun h ↦ h0 (hs h)
          have h0rs : (0 : Fin (d + 1)) ∉ r \ s := fun h ↦ h0 (Finset.mem_sdiff.mp h).1
          have hsdiff : (r \ s).preimage Fin.succ (Fin.succ_injective d).injOn =
              r' \ s.preimage Fin.succ (Fin.succ_injective d).injOn := by
            ext j; simp [r', Finset.mem_preimage, Finset.mem_sdiff]
          simp only [h0s, h0rs, ↓reduceIte, hsdiff]
    refine ⟨?_, hleib⟩
    refine ⟨fun r ↦ ?_,
      fun x' hx' t ht ↦ (hh₁.2.1 x' hx' t ht).mul (hh₂.2.1 x' hx' t ht),
      fun t ht ↦ (hasMixedPartialsOnOpen_mul_aux (hh₁.2.2.1 t ht) (hh₂.2.2.1 t ht)).1,
      fun t ht ↦ ?_⟩
    · have hcont_sum : ContinuousOn (fun x ↦ ∑ s ∈ r.powerset,
          mixedPartial s h₁ x * mixedPartial (r \ s) h₂ x) (openHyperrect u v) :=
        continuousOn_finset_sum' _ fun s _ ↦ (hh₁.1 s).mul (hh₂.1 (r \ s))
      exact hcont_sum.congr fun x hx ↦ hleib r x hx
    · have hp1 := (hasMixedPartialsOnOpen_mul_aux (hh₁.2.2.2 t ht) (hh₂.2.2.1 t ht)).1
      have hp2 := (hasMixedPartialsOnOpen_mul_aux (hh₁.2.2.1 t ht) (hh₂.2.2.2 t ht)).1
      exact (hp1.add hp2).congr fun x' hx' ↦
        (deriv_mul (hh₁.2.1 x' hx' t ht) (hh₂.2.1 x' hx' t ht)).symm

/-- Constant functions lie in `HasMixedPartialsOn a b`. -/
theorem HasMixedPartialsOn.const {d : ℕ} (a b : Fin d → ℝ) (c : ℝ) :
    HasMixedPartialsOn a b (fun _ ↦ c) :=
  ⟨1, zero_lt_one, HasMixedPartialsOnOpen.const _ _ c⟩

/-- `HasMixedPartialsOn` is closed under subtraction. -/
theorem HasMixedPartialsOn.sub {d : ℕ} {a b : Fin d → ℝ} {h₁ h₂ : (Fin d → ℝ) → ℝ}
    (hh₁ : HasMixedPartialsOn a b h₁) (hh₂ : HasMixedPartialsOn a b h₂) :
    HasMixedPartialsOn a b (fun x ↦ h₁ x - h₂ x) := by
  obtain ⟨δ₁, hδ₁, ho₁⟩ := hh₁
  obtain ⟨δ₂, hδ₂, ho₂⟩ := hh₂
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  have h1 : HasMixedPartialsOnOpen (fun j ↦ a j - min δ₁ δ₂) (fun j ↦ b j + min δ₁ δ₂) h₁ :=
    ho₁.mono (fun j ↦ by linarith [min_le_left δ₁ δ₂]) (fun j ↦ by linarith [min_le_left δ₁ δ₂])
  have h2 : HasMixedPartialsOnOpen (fun j ↦ a j - min δ₁ δ₂) (fun j ↦ b j + min δ₁ δ₂) h₂ :=
    ho₂.mono (fun j ↦ by linarith [min_le_right δ₁ δ₂]) (fun j ↦ by linarith [min_le_right δ₁ δ₂])
  exact h1.sub h2

/-- `HasMixedPartialsOn` is closed under multiplication. -/
theorem HasMixedPartialsOn.mul {d : ℕ} {a b : Fin d → ℝ} {h₁ h₂ : (Fin d → ℝ) → ℝ}
    (hh₁ : HasMixedPartialsOn a b h₁) (hh₂ : HasMixedPartialsOn a b h₂) :
    HasMixedPartialsOn a b (fun x ↦ h₁ x * h₂ x) := by
  obtain ⟨δ₁, hδ₁, ho₁⟩ := hh₁
  obtain ⟨δ₂, hδ₂, ho₂⟩ := hh₂
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  have h1 : HasMixedPartialsOnOpen (fun j ↦ a j - min δ₁ δ₂) (fun j ↦ b j + min δ₁ δ₂) h₁ :=
    ho₁.mono (fun j ↦ by linarith [min_le_left δ₁ δ₂]) (fun j ↦ by linarith [min_le_left δ₁ δ₂])
  have h2 : HasMixedPartialsOnOpen (fun j ↦ a j - min δ₁ δ₂) (fun j ↦ b j + min δ₁ δ₂) h₂ :=
    ho₂.mono (fun j ↦ by linarith [min_le_right δ₁ δ₂]) (fun j ↦ by linarith [min_le_right δ₁ δ₂])
  exact (hasMixedPartialsOnOpen_mul_aux h1 h2).1

/-- If `g` lies in `HasMixedPartialsOn a b`, then so does $1 - g^2$ (used in Eq. `eq:qmc_var`
`main.tex:349`). -/
theorem HasMixedPartialsOn.one_sub_sq {d : ℕ} {a b : Fin d → ℝ} {g : (Fin d → ℝ) → ℝ}
    (hg : HasMixedPartialsOn a b g) :
    HasMixedPartialsOn a b (fun x ↦ 1 - g x ^ 2) := by
  have heq : (fun x ↦ 1 - g x ^ 2) = fun x ↦ 1 - g x * g x := by ext x; ring
  rw [heq]
  exact (HasMixedPartialsOn.const a b 1).sub (hg.mul hg)

/-- Coordinate projections $x \mapsto x_k$ lie in `HasMixedPartialsOn a b`. -/
theorem HasMixedPartialsOn.coord {d : ℕ} (a b : Fin d → ℝ) (k : Fin d) :
    HasMixedPartialsOn a b (fun x ↦ x k) := by
  have hopen : ∀ {n : ℕ} (u v : Fin n → ℝ) (k : Fin n),
      HasMixedPartialsOnOpen u v (fun x ↦ x k) := by
    intro n
    induction n with
    | zero => intro _ _ k; exact Fin.elim0 k
    | succ m ih =>
      intro u v k
      refine Fin.cases ?_ (fun k' ↦ ?_) k
      · have hmp : ∀ (r : Finset (Fin (m + 1))) (x : Fin (m + 1) → ℝ),
            mixedPartial r (fun y ↦ y 0) x =
              if r = ∅ then x 0 else if r = {0} then 1 else 0 := by
          intro r x
          by_cases hr0 : r = ∅
          · subst hr0; simp [mixedPartial_empty]
          · by_cases h0 : (0 : Fin (m + 1)) ∈ r
            · simp only [mixedPartial, h0, ↓reduceIte, hr0, Fin.cons_zero]
              have hder : (fun _ : Fin m → ℝ ↦ deriv (fun t : ℝ ↦ t) (x 0)) = fun _ ↦ 1 := by
                ext; simp
              rw [hder]
              by_cases hr' : (r.preimage Fin.succ (Fin.succ_injective m).injOn).Nonempty
              · have hne : r ≠ {0} := by
                  intro hEq; subst hEq; obtain ⟨j, hj⟩ := hr'
                  simp [Finset.mem_preimage, Fin.succ_ne_zero] at hj
                simp [hne, mixedPartial_const hr' 1]
              · have hreq : r = {0} := by
                  ext i
                  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
                  · simp [h0]
                  · simp only [Finset.mem_singleton, Fin.succ_ne_zero, iff_false]
                    intro hj
                    exact hr' ⟨j, Finset.mem_preimage.mpr hj⟩
                subst hreq
                simp [Finset.not_nonempty_iff_eq_empty.mp hr', mixedPartial_empty]
            · simp only [mixedPartial, h0, ↓reduceIte, hr0, Fin.cons_zero]
              have hne : r ≠ {0} := by intro hEq; subst hEq; simp at h0
              have hr' : (r.preimage Fin.succ (Fin.succ_injective m).injOn).Nonempty := by
                obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hr0
                rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
                · exact absurd hi h0
                · exact ⟨j, Finset.mem_preimage.mpr hi⟩
              simp [hne, mixedPartial_const hr' (x 0)]
        refine ⟨fun r ↦ ?_, fun _ _ t _ ↦ differentiableAt_id,
          fun t _ ↦ HasMixedPartialsOnOpen.const _ _ t, fun t _ ↦ ?_⟩
        · have heq : mixedPartial r (fun y : Fin (m + 1) → ℝ ↦ y 0) =
              fun x ↦ if r = ∅ then x 0 else if r = {0} then 1 else 0 := funext (hmp r)
          rw [heq]
          split_ifs
          · exact (continuous_apply 0).continuousOn
          · exact continuousOn_const
          · exact continuousOn_const
        · have : (fun x' : Fin m → ℝ ↦
              deriv (fun s : ℝ ↦ Fin.cons (α := fun _ : Fin (m + 1) ↦ ℝ) s x' 0) t) =
              fun _ ↦ 1 := by ext; simp
          rw [this]; exact HasMixedPartialsOnOpen.const _ _ 1
      · have hmp : ∀ (r : Finset (Fin (m + 1))) (x : Fin (m + 1) → ℝ),
            mixedPartial r (fun y ↦ y k'.succ) x =
              if (0 : Fin (m + 1)) ∈ r then 0
              else mixedPartial (r.preimage Fin.succ (Fin.succ_injective m).injOn)
                (fun y' ↦ y' k') (fun j ↦ x j.succ) := by
          intro r x
          simp only [mixedPartial]
          split_ifs with h0
          · have hder : (fun x' : Fin m → ℝ ↦ deriv (fun _ : ℝ ↦ x' k') (x 0)) = fun _ ↦ 0 := by
              ext x'; simp
            simp only [Fin.cons_succ, hder]
            by_cases hr' : (r.preimage Fin.succ (Fin.succ_injective m).injOn).Nonempty
            · exact mixedPartial_const hr' 0 _
            · rw [Finset.not_nonempty_iff_eq_empty.mp hr', mixedPartial_empty]
          · rfl
        refine ⟨fun r ↦ ?_, fun x' _ _ _ ↦ differentiableAt_const (x' k'),
          fun _ _ ↦ ih _ _ k', fun t _ ↦ ?_⟩
        · have heq : mixedPartial r (fun y : Fin (m + 1) → ℝ ↦ y k'.succ) =
              fun x ↦ if (0 : Fin (m + 1)) ∈ r then 0
                else mixedPartial (r.preimage Fin.succ (Fin.succ_injective m).injOn)
                  (fun y' ↦ y' k') (fun j ↦ x j.succ) := funext (hmp r)
          rw [heq]
          split_ifs
          · exact continuousOn_const
          · have htail : Continuous (fun x : Fin (m + 1) → ℝ ↦ fun j : Fin m ↦ x j.succ) :=
              continuous_pi fun j ↦ continuous_apply j.succ
            refine ((ih (fun j ↦ u j.succ) (fun j ↦ v j.succ) k').continuousOn_mixedPartial _).comp
              htail.continuousOn fun x hx ↦ ?_
            rw [mem_openHyperrect_iff] at hx ⊢
            exact fun j ↦ hx j.succ
        · have : (fun x' : Fin m → ℝ ↦
              deriv (fun s : ℝ ↦ Fin.cons (α := fun _ : Fin (m + 1) ↦ ℝ) s x' k'.succ) t) =
              fun _ ↦ 0 := by ext x'; simp
          rw [this]; exact HasMixedPartialsOnOpen.const _ _ 0
  exact ⟨1, zero_lt_one, hopen _ _ k⟩

/-! ### Coordinatewise chain rule for `mixedPartial` -/

/-- Coordinatewise $C^1$ chain rule for `mixedPartial` and `HasMixedPartialsOnOpen`. -/
theorem hasMixedPartialsOnOpen_comp_coord :
    ∀ {d : ℕ} {u v a' b' : Fin d → ℝ} {φ φ' : Fin d → ℝ → ℝ} {h : (Fin d → ℝ) → ℝ},
      (∀ j, ContinuousOn (φ j) (Set.Ioo (u j) (v j))) →
      (∀ j, ContinuousOn (φ' j) (Set.Ioo (u j) (v j))) →
      (∀ j, ∀ t ∈ Set.Ioo (u j) (v j), HasDerivAt (φ j) (φ' j t) t) →
      (∀ j, ∀ t ∈ Set.Ioo (u j) (v j), φ j t ∈ Set.Ioo (a' j) (b' j)) →
      HasMixedPartialsOnOpen a' b' h →
      HasMixedPartialsOnOpen u v (fun t ↦ h (fun j ↦ φ j (t j))) ∧
      (∀ r : Finset (Fin d), ∀ t ∈ openHyperrect u v,
        mixedPartial r (fun s ↦ h (fun j ↦ φ j (s j))) t =
          (∏ j ∈ r, φ' j (t j)) * mixedPartial r h (fun j ↦ φ j (t j)))
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => by
    refine ⟨trivial, fun r t _ ↦ ?_⟩
    have hr : r = ∅ := Finset.eq_empty_of_isEmpty r
    subst hr
    simp [mixedPartial]
  | d + 1, u, v, a', b', φ, φ', h, hφ_cont, hφ'_cont, hφ_deriv, hφ_mem, hh => by
    have hcons_eq : ∀ (s : ℝ) (y' : Fin d → ℝ),
        (fun j : Fin (d + 1) ↦ φ j (Fin.cons (α := fun _ : Fin (d + 1) ↦ ℝ) s y' j)) =
          Fin.cons (φ 0 s) (fun j : Fin d ↦ φ j.succ (y' j)) := by
      intro s y'; ext j; refine Fin.cases rfl (fun _ ↦ rfl) j
    have hchain : ∀ r : Finset (Fin (d + 1)), ∀ t ∈ openHyperrect u v,
        mixedPartial r (fun s ↦ h (fun j ↦ φ j (s j))) t =
          (∏ j ∈ r, φ' j (t j)) * mixedPartial r h (fun j ↦ φ j (t j)) := by
      intro r t ht
      have ht0 : t 0 ∈ Set.Ioo (u 0) (v 0) := (mem_openHyperrect_iff.mp ht) 0
      have ht' : (fun j : Fin d ↦ t j.succ) ∈
          openHyperrect (fun j ↦ u j.succ) (fun j ↦ v j.succ) := by
        rw [mem_openHyperrect_iff]; intro j; exact (mem_openHyperrect_iff.mp ht) j.succ
      let r' : Finset (Fin d) := r.preimage Fin.succ (Fin.succ_injective d).injOn
      have hprod_r' : ∏ j ∈ r', φ' j.succ (t j.succ) =
          ∏ i ∈ r.erase 0, φ' i (t i) := by
        refine Finset.prod_bij (fun j _ ↦ j.succ) ?_ ?_ ?_ ?_
        · intro j hj
          exact Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j, Finset.mem_preimage.mp hj⟩
        · intro j₁ _ j₂ _ hEq; exact Fin.succ_injective d hEq
        · intro i hi
          rw [Finset.mem_erase] at hi
          rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
          · exact absurd rfl hi.1
          · exact ⟨j, Finset.mem_preimage.mpr hi.2, rfl⟩
        · intro _ _; rfl
      by_cases h0 : (0 : Fin (d + 1)) ∈ r
      · simp only [mixedPartial, h0, ↓reduceIte]
        have hder : ∀ y' ∈ openHyperrect (fun j : Fin d ↦ u j.succ) (fun j ↦ v j.succ),
            deriv (fun s ↦ h (fun j ↦ φ j (Fin.cons s y' j))) (t 0) =
              φ' 0 (t 0) *
                deriv (fun z ↦ h (Fin.cons z (fun j : Fin d ↦ φ j.succ (y' j)))) (φ 0 (t 0)) := by
          intro y' hy'
          simp_rw [hcons_eq]
          have hΦy' : (fun j : Fin d ↦ φ j.succ (y' j)) ∈
              openHyperrect (fun j ↦ a' j.succ) (fun j ↦ b' j.succ) := by
            rw [mem_openHyperrect_iff]; intro j
            exact hφ_mem j.succ (y' j) ((mem_openHyperrect_iff.mp hy') j)
          have hdiff_h : DifferentiableAt ℝ
              (fun z ↦ h (Fin.cons z (fun j : Fin d ↦ φ j.succ (y' j)))) (φ 0 (t 0)) :=
            hh.2.1 _ hΦy' (φ 0 (t 0)) (hφ_mem 0 (t 0) ht0)
          have hcomp : HasDerivAt (fun s ↦ h (Fin.cons (φ 0 s) (fun j : Fin d ↦ φ j.succ (y' j))))
              (deriv (fun z ↦ h (Fin.cons z (fun j : Fin d ↦ φ j.succ (y' j)))) (φ 0 (t 0)) *
                φ' 0 (t 0)) (t 0) :=
            hdiff_h.hasDerivAt.comp (t 0) (hφ_deriv 0 (t 0) ht0)
          rw [hcomp.deriv, mul_comm]
        rw [mixedPartial_congr_open r' hder _ ht', mixedPartial_const_mul]
        have ih := hasMixedPartialsOnOpen_comp_coord
          (fun j ↦ hφ_cont j.succ) (fun j ↦ hφ'_cont j.succ)
          (fun j ↦ hφ_deriv j.succ) (fun j ↦ hφ_mem j.succ)
          (hh.2.2.2 (φ 0 (t 0)) (hφ_mem 0 (t 0) ht0))
        rw [ih.2 r' _ ht', ← mul_assoc, hprod_r',
          Finset.mul_prod_erase r (fun i ↦ φ' i (t i)) h0]
      · simp only [mixedPartial, h0, ↓reduceIte]
        have hcongr_slice : ∀ y' ∈ openHyperrect (fun j : Fin d ↦ u j.succ) (fun j ↦ v j.succ),
            h (fun j ↦ φ j (Fin.cons (α := fun _ : Fin (d + 1) ↦ ℝ) (t 0) y' j)) =
              h (Fin.cons (φ 0 (t 0)) (fun j : Fin d ↦ φ j.succ (y' j))) := by
          intro y' _; rw [hcons_eq]
        rw [mixedPartial_congr_open r' hcongr_slice _ ht']
        have ih := hasMixedPartialsOnOpen_comp_coord
          (fun j ↦ hφ_cont j.succ) (fun j ↦ hφ'_cont j.succ)
          (fun j ↦ hφ_deriv j.succ) (fun j ↦ hφ_mem j.succ)
          (hh.2.2.1 (φ 0 (t 0)) (hφ_mem 0 (t 0) ht0))
        rw [ih.2 r' _ ht', hprod_r', Finset.erase_eq_of_notMem h0]
    refine ⟨?_, hchain⟩
    have hΦ_cont : ContinuousOn (fun t : Fin (d + 1) → ℝ ↦ fun j ↦ φ j (t j))
        (openHyperrect u v) := by
      refine continuousOn_pi.mpr fun j ↦ ?_
      exact (hφ_cont j).comp (continuous_apply j).continuousOn
        fun t ht ↦ (mem_openHyperrect_iff.mp ht) j
    have hΦ_maps : Set.MapsTo (fun t : Fin (d + 1) → ℝ ↦ fun j ↦ φ j (t j))
        (openHyperrect u v) (openHyperrect a' b') := by
      intro t ht
      rw [mem_openHyperrect_iff] at ht ⊢
      exact fun j ↦ hφ_mem j (t j) (ht j)
    refine ⟨fun r ↦ ?_, fun x' hx' t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have hprod_cont : ContinuousOn (fun t : Fin (d + 1) → ℝ ↦ ∏ j ∈ r, φ' j (t j))
          (openHyperrect u v) := by
        refine continuousOn_finset_prod' _ fun j _ ↦ ?_
        exact (hφ'_cont j).comp (continuous_apply j).continuousOn
          fun t ht ↦ (mem_openHyperrect_iff.mp ht) j
      have hcomp_cont : ContinuousOn
          (fun t ↦ (∏ j ∈ r, φ' j (t j)) * mixedPartial r h (fun j ↦ φ j (t j)))
          (openHyperrect u v) :=
        hprod_cont.mul ((hh.1 r).comp hΦ_cont hΦ_maps)
      exact hcomp_cont.congr fun t ht ↦ hchain r t ht
    · have hcons_s : (fun s ↦ h (fun j : Fin (d + 1) ↦ φ j (Fin.cons s x' j))) =
          fun s ↦ h (Fin.cons (φ 0 s) (fun j : Fin d ↦ φ j.succ (x' j))) := by
        ext s; rw [hcons_eq]
      rw [hcons_s]
      have hΦx' : (fun j : Fin d ↦ φ j.succ (x' j)) ∈
          openHyperrect (fun j ↦ a' j.succ) (fun j ↦ b' j.succ) := by
        rw [mem_openHyperrect_iff]; intro j
        exact hφ_mem j.succ (x' j) ((mem_openHyperrect_iff.mp hx') j)
      exact (hh.2.1 _ hΦx' (φ 0 t) (hφ_mem 0 t ht)).comp t (hφ_deriv 0 t ht).differentiableAt
    · have ih := hasMixedPartialsOnOpen_comp_coord
        (fun j ↦ hφ_cont j.succ) (fun j ↦ hφ'_cont j.succ)
        (fun j ↦ hφ_deriv j.succ) (fun j ↦ hφ_mem j.succ)
        (hh.2.2.1 (φ 0 t) (hφ_mem 0 t ht))
      refine ih.1.congr fun x' _ ↦ ?_
      dsimp only
      rw [hcons_eq]
    · have ih := hasMixedPartialsOnOpen_comp_coord
        (fun j ↦ hφ_cont j.succ) (fun j ↦ hφ'_cont j.succ)
        (fun j ↦ hφ_deriv j.succ) (fun j ↦ hφ_mem j.succ)
        (hh.2.2.2 (φ 0 t) (hφ_mem 0 t ht))
      refine (ih.1.const_mul (φ' 0 t)).congr fun x' hx' ↦ ?_
      have hcons_s : (fun s ↦ h (fun j : Fin (d + 1) ↦ φ j (Fin.cons s x' j))) =
          fun s ↦ h (Fin.cons (φ 0 s) (fun j : Fin d ↦ φ j.succ (x' j))) := by
        ext s; rw [hcons_eq]
      rw [hcons_s]
      have hΦx' : (fun j : Fin d ↦ φ j.succ (x' j)) ∈
          openHyperrect (fun j ↦ a' j.succ) (fun j ↦ b' j.succ) := by
        rw [mem_openHyperrect_iff]; intro j
        exact hφ_mem j.succ (x' j) ((mem_openHyperrect_iff.mp hx') j)
      have hdiff_h := hh.2.1 _ hΦx' (φ 0 t) (hφ_mem 0 t ht)
      have hcomp : HasDerivAt (fun s ↦ h (Fin.cons (φ 0 s) (fun j : Fin d ↦ φ j.succ (x' j))))
          (deriv (fun s ↦ h (Fin.cons s (fun j : Fin d ↦ φ j.succ (x' j)))) (φ 0 t) *
            φ' 0 t) t :=
        hdiff_h.hasDerivAt.comp t (hφ_deriv 0 t ht)
      rw [hcomp.deriv, mul_comm]

/-! ### Hardy–Krause variation -/

/-- The Hardy–Krause variation $V_{\mathrm{HK}}(h; V)$ on $V = \prod_{j=0}^{d-1} [a_j, b_j]$,
anchored at the upper corner $\mathbf{b}$ of $V$ (repaired Eq. (281) `main.tex:281, 284`):
$$V_{\mathrm{HK}}(h; V) = \sum_{\emptyset \ne r \subseteq \{0, \dots, d-1\}}
  \int_{V_r} \left| \frac{\partial^{|r|} h(\mathbf{x}_r, \mathbf{b}_{r^c})}{\partial \mathbf{x}_r}
  \right| d\mathbf{x}_r.$$ -/
noncomputable def hardyKrauseVariation {d : ℕ} (a b : Fin d → ℝ)
    (h : (Fin d → ℝ) → ℝ) : ℝ :=
  ∑ r ∈ Finset.univ.filter (fun r : Finset (Fin d) ↦ r.Nonempty),
    faceIntegral a b r (fun x ↦ |mixedPartial r h x|)

/-- The Hardy–Krause variation on the unit cube $[0, 1]^d$. -/
noncomputable def hardyKrauseVariationUnitCube {d : ℕ} (h : (Fin d → ℝ) → ℝ) : ℝ :=
  hardyKrauseVariation (fun _ ↦ 0) (fun _ ↦ 1) h

/-- Sum formula for `hardyKrauseVariation`. -/
theorem hardyKrauseVariation_eq_sum {d : ℕ} (a b : Fin d → ℝ) (h : (Fin d → ℝ) → ℝ) :
    hardyKrauseVariation a b h =
      ∑ r ∈ Finset.univ.filter (fun r : Finset (Fin d) ↦ r.Nonempty),
        faceIntegral a b r (fun x ↦ |mixedPartial r h x|) := by
  unfold hardyKrauseVariation; rfl

/-- Unit-cube specialization formula for `hardyKrauseVariationUnitCube`. -/
theorem hardyKrauseVariationUnitCube_eq {d : ℕ} (h : (Fin d → ℝ) → ℝ) :
    hardyKrauseVariationUnitCube h = hardyKrauseVariation (fun _ ↦ 0) (fun _ ↦ 1) h := by
  unfold hardyKrauseVariationUnitCube; rfl

/-- Nonnegativity of `hardyKrauseVariation`. -/
theorem hardyKrauseVariation_nonneg {d : ℕ} (a b : Fin d → ℝ) (h : (Fin d → ℝ) → ℝ) :
    0 ≤ hardyKrauseVariation a b h :=
  Finset.sum_nonneg fun r _ ↦ faceIntegral_nonneg a b r fun _ ↦ abs_nonneg _

end

end Papers.arxiv_2509_14451
