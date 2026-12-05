module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Hyun Nam, Hyun-Young Park, Jiyoung
   Yun, Ashutosh Rai, Si-Hyeon Lee, Joonwoo Bae, "Enhancing Sum Capacity via Quantum and
   No-Signaling Cooperation Between Transmitters", arXiv:2509.08219v3,
   https://arxiv.org/abs/2509.08219. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite

import PaperLib.Analysis.Matrix.SkewHermitianSpectral
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Classical, Quantum, and No-Signaling Cooperation Between Transmitters

Multipartite transmitter cooperation distributions from Section II-B of Nam, Park, Yun, Rai,
Lee, and Bae (`arXiv:2509.08219v3`):

1. **Cooperation types**: `CooperationType` (`.classical`, `.quantum`, `.noSignaling`) with its
   equivalence to `Fin 3`, `Fintype`, and `LinearOrder` instances.
2. **Cooperation classes (`Definition 1`)**: deterministic product channels
   `deterministicStrategy`, shared-randomness classical cooperation `IsClassicalCooperation` and
   its convex-extremal deterministic product decomposition, positive operator-valued measures
   `IsPOVM`, Born-rule quantum cooperation `IsQuantumCooperation`, marginal-invariance
   no-signaling cooperation `IsNoSignalingCooperation`, and the hierarchy sets `cooperationSet`.
3. **General inclusion hierarchy (`Section II-B`)**:
   $\mathcal{E}^{\mathrm{C}} \subseteq \mathcal{E}^{\mathrm{Q}} \subseteq
   \mathcal{E}^{\mathrm{NS}}$.

## Main declarations

- `Papers.arxiv_2509_08219.CooperationType`,
  `Papers.arxiv_2509_08219.deterministicStrategy`,
  `Papers.arxiv_2509_08219.IsNoSignalingCooperation`,
  `Papers.arxiv_2509_08219.isNoSignalingCooperation_iff_exists_marginal`,
  `Papers.arxiv_2509_08219.IsPOVM`,
  `Papers.arxiv_2509_08219.IsClassicalCooperation`,
  `Papers.arxiv_2509_08219.isClassicalCooperation_of_pi`,
  `Papers.arxiv_2509_08219.isClassicalCooperation_of_deterministic`,
  `Papers.arxiv_2509_08219.isClassicalCooperation_iff_exists_fintype`,
  `Papers.arxiv_2509_08219.exists_deterministic_le_of_isClassicalCooperation`,
  `Papers.arxiv_2509_08219.exists_deterministic_ge_of_isClassicalCooperation`,
  `Papers.arxiv_2509_08219.IsQuantumCooperation`,
  `Papers.arxiv_2509_08219.cooperationSet`,
  `Papers.arxiv_2509_08219.IsClassicalCooperation.isQuantumCooperation`,
  `Papers.arxiv_2509_08219.IsQuantumCooperation.isNoSignalingCooperation`,
  `Papers.arxiv_2509_08219.cooperationSet_classical_subset_quantum`,
  `Papers.arxiv_2509_08219.cooperationSet_quantum_subset_noSignaling`,
  `Papers.arxiv_2509_08219.cooperationSet_mono`.

## Source correspondence

In `2608_final.tex` (`arXiv:2509.08219v3`):
- Section II-B, Definition 1 (classical, quantum, and no-signaling cooperation):
  `CooperationType`, `IsClassicalCooperation`, `IsPOVM`, `IsQuantumCooperation`,
  `IsNoSignalingCooperation`, `cooperationSet`, `IsClassicalCooperation.isQuantumCooperation`,
  `IsQuantumCooperation.isNoSignalingCooperation`.
- Section II-B, containment hierarchy (weak inclusions):
  `cooperationSet_classical_subset_quantum`, `cooperationSet_quantum_subset_noSignaling`,
  `cooperationSet_mono`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ComplexOrder ENNReal NNReal Matrix Kronecker
open Finset Function InformationTheory Matrix Set

namespace Papers.arxiv_2509_08219

/-! ### 1. Cooperation types and conditional distributions -/

/-- Classification of pre-shared cooperation resources between transmitters or players:
`.classical` (shared randomness), `.quantum` (shared quantum state and local POVMs), and
`.noSignaling` (marginal independence of remote inputs). -/
inductive CooperationType : Type
  | classical | quantum | noSignaling
  deriving DecidableEq

/-- Rank embedding of `CooperationType` into `Fin 3` (`.classical ↦ 0`, `.quantum ↦ 1`,
`.noSignaling ↦ 2`). -/
def CooperationType.toFin : CooperationType → Fin 3
  | .classical => 0 | .quantum => 1 | .noSignaling => 2

/-- Inverse of `CooperationType.toFin`. -/
def CooperationType.ofFin : Fin 3 → CooperationType
  | ⟨0, _⟩ => .classical | ⟨1, _⟩ => .quantum | ⟨2, _⟩ => .noSignaling

/-- Equivalence between `CooperationType` and `Fin 3`. -/
def CooperationType.equivFin3 : CooperationType ≃ Fin 3 where
  toFun := CooperationType.toFin
  invFun := CooperationType.ofFin
  left_inv r := by cases r <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype CooperationType := Fintype.ofEquiv (Fin 3) CooperationType.equivFin3.symm
instance : LinearOrder CooperationType :=
  LinearOrder.lift' CooperationType.toFin CooperationType.equivFin3.injective

section CooperationDefs
variable {ι : Type*} {Q A : ι → Type*}

/-- The deterministic product channel `q ↦ PMF.pure (fun i ↦ f i (q i))` induced by local functions
`f : ∀ i, Q i → A i`. -/
def deterministicStrategy (f : ∀ i : ι, Q i → A i) :
    DiscreteChannel (∀ i : ι, Q i) (∀ i : ι, A i) := fun q ↦ PMF.pure (fun i ↦ f i (q i))

/-- Definitional expansion of `deterministicStrategy`. -/
theorem deterministicStrategy_def (f : ∀ i : ι, Q i → A i) :
    deterministicStrategy f = fun q ↦ PMF.pure (fun i ↦ f i (q i)) := rfl

/-- Evaluation of `deterministicStrategy f` at `(q, a)`. -/
@[simp, grind =]
theorem deterministicStrategy_apply (f : ∀ i : ι, Q i → A i) (q : ∀ i, Q i) (a : ∀ i, A i) :
    deterministicStrategy f q a = PMF.pure (fun i ↦ f i (q i)) a := rfl

/-- A multipartite conditional distribution `P : DiscreteChannel (∀ i, Q i) (∀ i, A i)` is a
*no-signaling cooperation* if for every party `i : ι`, the marginal distribution of `a i` under
`P q` depends only on `q i`. -/
def IsNoSignalingCooperation (P : DiscreteChannel (∀ i : ι, Q i) (∀ i : ι, A i)) : Prop :=
  ∀ (i : ι) (q q' : ∀ j : ι, Q j), q i = q' i →
    (P q).map (fun a ↦ a i) = (P q').map (fun a ↦ a i)

/-- Definitional expansion of `IsNoSignalingCooperation`. -/
theorem isNoSignalingCooperation_def (P : DiscreteChannel (∀ i : ι, Q i) (∀ i : ι, A i)) :
    IsNoSignalingCooperation P =
      (∀ (i : ι) (q q' : ∀ j : ι, Q j), q i = q' i →
        (P q).map (fun a ↦ a i) = (P q').map (fun a ↦ a i)) := rfl

/-- Equivalence characterization of `IsNoSignalingCooperation`. -/
@[simp, grind =]
theorem isNoSignalingCooperation_iff {P : DiscreteChannel (∀ i : ι, Q i) (∀ i : ι, A i)} :
    IsNoSignalingCooperation P ↔
      ∀ (i : ι) (q q' : ∀ j : ι, Q j), q i = q' i →
        (P q).map (fun a ↦ a i) = (P q').map (fun a ↦ a i) := Iff.rfl

/-- On nonempty question alphabets, `IsNoSignalingCooperation P` is equivalent to the existence of
single-party marginal channels `marg : ∀ i, Q i → PMF (A i)` such that `(P q).map (fun a ↦ a i) =
marg i (q i)` for all `i` and `q`. -/
theorem isNoSignalingCooperation_iff_exists_marginal [∀ i, Nonempty (Q i)]
    {P : DiscreteChannel (∀ i : ι, Q i) (∀ i : ι, A i)} :
    IsNoSignalingCooperation P ↔
      ∃ marg : ∀ i : ι, Q i → PMF (A i),
        ∀ (i : ι) (q : ∀ j, Q j), (P q).map (fun a ↦ a i) = marg i (q i) := by
  classical
  refine ⟨fun hNS ↦ ?_, fun ⟨marg, hmarg⟩ i q q' hqq' ↦ by rw [hmarg i q, hmarg i q', hqq']⟩
  let q₀ : ∀ j : ι, Q j := fun j ↦ Classical.arbitrary (Q j)
  refine ⟨fun i q_i ↦ (P (Function.update q₀ i q_i)).map (fun a ↦ a i), fun i q ↦ ?_⟩
  exact hNS i q (Function.update q₀ i (q i)) (Function.update_self i (q i) q₀).symm

/-- A finite family of `d × d` complex matrices `M : α → Matrix (Fin d) (Fin d) ℂ` is a *positive
operator-valued measure* (POVM) if every `M a` is positive semidefinite and `∑ a, M a = 1`. -/
def IsPOVM {d : ℕ} {α : Type*} [Fintype α] (M : α → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  (∀ a, (M a).PosSemidef) ∧ ∑ a : α, M a = 1

/-- Definitional expansion of `IsPOVM`. -/
theorem isPOVM_def {d : ℕ} {α : Type*} [Fintype α] (M : α → Matrix (Fin d) (Fin d) ℂ) :
    IsPOVM M = ((∀ a, (M a).PosSemidef) ∧ ∑ a : α, M a = 1) := rfl

/-- Equivalence characterization of `IsPOVM`. -/
@[simp, grind =]
theorem isPOVM_iff {d : ℕ} {α : Type*} [Fintype α] {M : α → Matrix (Fin d) (Fin d) ℂ} :
    IsPOVM M ↔ (∀ a, (M a).PosSemidef) ∧ ∑ a : α, M a = 1 := Iff.rfl

variable [Fintype ι]

/-- A multipartite conditional distribution `P : DiscreteChannel (∀ i, Q i) (∀ i, A i)` is a
*classical cooperation* if it is a finite shared-randomness mixture of independent local channels
$P(a \mid q) = \sum_{v \in \mathrm{Fin}\,m} P_V(v) \prod_{i} P_{A_i \mid Q_i, V}(a_i \mid q_i, v)$.
-/
def IsClassicalCooperation (P : DiscreteChannel (∀ i : ι, Q i) (∀ i : ι, A i)) : Prop :=
  ∃ (m : ℕ) (pV : PMF (Fin m)) (loc : ∀ i : ι, Q i → Fin m → PMF (A i)),
    ∀ q a, P q a = ∑ v : Fin m, pV v * ∏ i : ι, loc i (q i) v (a i)

/-- Definitional expansion of `IsClassicalCooperation`. -/
theorem isClassicalCooperation_def (P : DiscreteChannel (∀ i : ι, Q i) (∀ i : ι, A i)) :
    IsClassicalCooperation P =
      (∃ (m : ℕ) (pV : PMF (Fin m)) (loc : ∀ i : ι, Q i → Fin m → PMF (A i)),
        ∀ q a, P q a = ∑ v : Fin m, pV v * ∏ i : ι, loc i (q i) v (a i)) := rfl

/-- Equivalence characterization of `IsClassicalCooperation`. -/
@[simp, grind =]
theorem isClassicalCooperation_iff {P : DiscreteChannel (∀ i : ι, Q i) (∀ i : ι, A i)} :
    IsClassicalCooperation P ↔
      ∃ (m : ℕ) (pV : PMF (Fin m)) (loc : ∀ i : ι, Q i → Fin m → PMF (A i)),
        ∀ q a, P q a = ∑ v : Fin m, pV v * ∏ i : ι, loc i (q i) v (a i) := Iff.rfl

/-- An independent product of local channels `fun q ↦ PMF.pi (fun i ↦ loc i (q i))` is a classical
cooperation. -/
theorem isClassicalCooperation_of_pi (loc : ∀ i : ι, Q i → PMF (A i)) :
    IsClassicalCooperation (fun q ↦ PMF.pi (fun i ↦ loc i (q i))) :=
  ⟨1, PMF.pure 0, fun i q_i _ ↦ loc i q_i, fun _ _ ↦ by simp⟩

/-- Every deterministic product strategy `deterministicStrategy f` is a classical cooperation. -/
theorem isClassicalCooperation_of_deterministic (f : ∀ i : ι, Q i → A i) :
    IsClassicalCooperation (deterministicStrategy f) := by
  have heq : deterministicStrategy f = fun q ↦ PMF.pi (fun i ↦ PMF.pure (f i (q i))) := by
    ext q a; classical
    simp only [deterministicStrategy_apply, PMF.pure_apply, PMF.pi_apply]
    by_cases h : a = fun i ↦ f i (q i)
    · subst h; simp
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp h; simp only [h, ↓reduceIte]
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm
  rw [heq]; exact isClassicalCooperation_of_pi (fun i q_i ↦ PMF.pure (f i q_i))

/-- `IsClassicalCooperation P` is equivalent to shared-randomness decomposition over an arbitrary
finite type `V : Type` with `[Fintype V]`. -/
theorem isClassicalCooperation_iff_exists_fintype
    {P : DiscreteChannel (∀ i : ι, Q i) (∀ i : ι, A i)} :
    IsClassicalCooperation P ↔
      ∃ (V : Type) (_ : Fintype V) (pV : PMF V) (loc : ∀ i : ι, Q i → V → PMF (A i)),
        ∀ q a, P q a = ∑ v : V, pV v * ∏ i : ι, loc i (q i) v (a i) := by
  refine ⟨fun ⟨m, pV, loc, hP⟩ ↦ ⟨Fin m, inferInstance, pV, loc, hP⟩,
    fun ⟨V, hV, pV, loc, hP⟩ ↦ ?_⟩
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  refine ⟨Fintype.card V, pV.map e, fun i q_i v ↦ loc i q_i (e.symm v), fun q a ↦ ?_⟩
  rw [hP q a, ← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hmap : (pV.map e) v = pV (e.symm v) := by
    rw [PMF.map_apply, tsum_eq_single (e.symm v)]
    · simp
    · intro v' hv'; simp [show v ≠ e v' from fun h ↦ hv' (by rw [← e.symm_apply_apply v', ← h])]
  rw [hmap]

private lemma sum_pi_eval_eq {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (π : X → PMF Y) (x₀ : X) (y₀ : Y) :
    (∑ g : X → Y, if g x₀ = y₀ then ∏ x : X, (π x (g x)).toReal else 0) = (π x₀ y₀).toReal := by
  let e : (X → Y) ≃ Y × ({x : X // x ≠ x₀} → Y) := Equiv.piSplitAt x₀ (fun _ ↦ Y)
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ (y : Y) (h : {x : X // x ≠ x₀} → Y),
      (if e.symm (y, h) x₀ = y₀ then ∏ x : X, (π x (e.symm (y, h) x)).toReal else 0) =
        (if y = y₀ then (π x₀ y₀).toReal else 0) *
          ∏ x : {x : X // x ≠ x₀}, (π x.1 (h x)).toReal := fun y h ↦ by
    have hx₀ : e.symm (y, h) x₀ = y := by simp [e]
    rw [hx₀]
    by_cases hy : y = y₀
    · subst hy; simp only [↓reduceIte]; rw [Fintype.prod_eq_mul_prod_subtype_ne _ x₀, hx₀]
      congr 1; exact Finset.prod_congr rfl fun x _ ↦ by simp [e, x.2]
    · simp [hy]
  have hsub : (∑ h : {x : X // x ≠ x₀} → Y,
      ∏ x : {x : X // x ≠ x₀}, (π x.1 (h x)).toReal) = 1 := by
    rw [← Fintype.prod_sum fun (x : {x : X // x ≠ x₀}) (y : Y) ↦ (π x.1 y).toReal]
    simp [PMF.sum_toReal_eq_one]
  simp_rw [hterm, ← Finset.mul_sum, hsub, mul_one]
  rw [Finset.sum_eq_single y₀] <;> [simp; (intro y _ hy; simp [hy]);
    (intro h; exact False.elim (h (Finset.mem_univ y₀)))]

private lemma exists_pmf_deterministic_of_isClassicalCooperation
    [∀ i, Finite (Q i)] [∀ i, Finite (A i)]
    {P : DiscreteChannel (∀ i, Q i) (∀ i, A i)} (hP : IsClassicalCooperation P) :
    ∃ μ : PMF (∀ i, Q i → A i), ∀ q a, (P q a).toReal =
      ∑' f : ∀ i, Q i → A i,
        @ite ℝ ((fun i ↦ f i (q i)) = a) (Classical.propDecidable _) (μ f).toReal 0 := by
  classical
  have : ∀ i, Fintype (Q i) := fun i ↦ Fintype.ofFinite (Q i)
  have : ∀ i, Fintype (A i) := fun i ↦ Fintype.ofFinite (A i)
  rcases hP with ⟨m, pV, loc, hP⟩
  let ν : Fin m → PMF (∀ i, Q i → A i) := fun v ↦ PMF.pi (fun i ↦ PMF.pi (fun q_i ↦ loc i q_i v))
  refine ⟨pV.bind ν, fun q a ↦ ?_⟩
  have htoReal : (P q a).toReal =
      ∑ v : Fin m, (pV v).toReal * ∏ i : ι, (loc i (q i) v (a i)).toReal := by
    rw [hP q a, ENNReal.toReal_sum fun v _ ↦ ENNReal.mul_ne_top (pV.apply_ne_top v)
      (ENNReal.prod_ne_top fun i _ ↦ (loc i (q i) v).apply_ne_top (a i))]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [ENNReal.toReal_mul, ENNReal.toReal_prod]
  have hbind : ∀ f : ∀ i, Q i → A i, (pV.bind ν f).toReal =
      ∑ v : Fin m, (pV v).toReal * ∏ i : ι, ∏ q_i : Q i, (loc i q_i v (f i q_i)).toReal :=
    fun f ↦ by
      rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun v _ ↦
        ENNReal.mul_ne_top (pV.apply_ne_top v) ((ν v).apply_ne_top f)]
      exact Finset.sum_congr rfl fun v _ ↦ by
        simp only [ν, PMF.pi_apply, ENNReal.toReal_mul, ENNReal.toReal_prod]
  have hν_marginal : ∀ v : Fin m, (∏ i : ι, (loc i (q i) v (a i)).toReal) =
      ∑ f : ∀ i, Q i → A i, if (fun i ↦ f i (q i)) = a then
        ∏ i : ι, ∏ q_i : Q i, (loc i q_i v (f i q_i)).toReal else 0 := fun v ↦ by
    have hprod : (∏ i : ι, (loc i (q i) v (a i)).toReal) = ∏ i : ι, ∑ f_i : Q i → A i,
        if f_i (q i) = a i then ∏ q_i : Q i, (loc i q_i v (f_i q_i)).toReal else 0 :=
      Finset.prod_congr rfl fun i _ ↦ (sum_pi_eval_eq (fun q_i ↦ loc i q_i v) (q i) (a i)).symm
    rw [hprod, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    by_cases h : (fun i ↦ f i (q i)) = a
    · simp only [h, ↓reduceIte]; exact Finset.prod_congr rfl fun i _ ↦ by simp [congrFun h i]
    · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp h; simp only [h, ↓reduceIte]
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
  rw [tsum_fintype, htoReal]; simp_rw [hν_marginal, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  by_cases h : (fun i ↦ f i (q i)) = a
  · simp only [h, ↓reduceIte]; exact (hbind f).symm
  · simp [h]

/-- **Convex-extremal lower bound for classical cooperation**: for any classical cooperation `P` on
finite question and answer alphabets and any cost function `c : (∀ i, Q i) → (∀ i, A i) → ℝ`,
there exists a deterministic product strategy `f : ∀ i, Q i → A i` achieving at most the expected
cost under `P`. -/
theorem exists_deterministic_le_of_isClassicalCooperation
    [DecidableEq ι] [∀ i, Fintype (Q i)] [∀ i, Fintype (A i)]
    {P : DiscreteChannel (∀ i, Q i) (∀ i, A i)} (hP : IsClassicalCooperation P)
    (c : (∀ i, Q i) → (∀ i, A i) → ℝ) :
    ∃ f : ∀ i, Q i → A i,
      (∑ q, c q (fun i ↦ f i (q i))) ≤ ∑ q, ∑ a, (P q a).toReal * c q a := by
  classical
  obtain ⟨μ, hμ⟩ := exists_pmf_deterministic_of_isClassicalCooperation hP
  have hexp : (∑ q, ∑ a, (P q a).toReal * c q a) =
      ∑ f : ∀ i, Q i → A i, (μ f).toReal * (∑ q, c q (fun i ↦ f i (q i))) := by
    have hq : ∀ q, (∑ a, (P q a).toReal * c q a) =
        ∑ f : ∀ i, Q i → A i, (μ f).toReal * c q (fun i ↦ f i (q i)) := fun q ↦ by
      simp_rw [hμ q, tsum_fintype, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun f _ ↦ by simp
    simp_rw [hq, Finset.mul_sum]; exact Finset.sum_comm
  obtain ⟨f₀, _⟩ := μ.support_nonempty
  obtain ⟨f_min, _, hmin⟩ := Finset.exists_min_image Finset.univ
    (fun f : ∀ i, Q i → A i ↦ ∑ q, c q (fun i ↦ f i (q i))) ⟨f₀, Finset.mem_univ f₀⟩
  refine ⟨f_min, ?_⟩
  rw [hexp, ← one_mul (∑ q, c q (fun i ↦ f_min i (q i))), ← μ.sum_toReal_eq_one, Finset.sum_mul]
  exact Finset.sum_le_sum fun f hf ↦ mul_le_mul_of_nonneg_left (hmin f hf) ENNReal.toReal_nonneg

/-- **Convex-extremal upper bound for classical cooperation**: for any classical cooperation `P` on
finite question and answer alphabets and any payoff function `c : (∀ i, Q i) → (∀ i, A i) → ℝ`,
there exists a deterministic product strategy `f : ∀ i, Q i → A i` achieving at least the expected
payoff under `P`. -/
theorem exists_deterministic_ge_of_isClassicalCooperation
    [DecidableEq ι] [∀ i, Fintype (Q i)] [∀ i, Fintype (A i)]
    {P : DiscreteChannel (∀ i, Q i) (∀ i, A i)} (hP : IsClassicalCooperation P)
    (c : (∀ i, Q i) → (∀ i, A i) → ℝ) :
    ∃ f : ∀ i, Q i → A i,
      (∑ q, ∑ a, (P q a).toReal * c q a) ≤ ∑ q, c q (fun i ↦ f i (q i)) := by
  classical
  obtain ⟨f, hf⟩ := exists_deterministic_le_of_isClassicalCooperation hP (fun q a ↦ -c q a)
  refine ⟨f, ?_⟩; simp only [Finset.sum_neg_distrib, mul_neg] at hf; linarith

/-- A multipartite conditional distribution `P : DiscreteChannel (∀ i, Q i) (∀ i, A i)` is a
*quantum cooperation* if there exist finite Hilbert space dimensions `d : ι → ℕ`, a multipartite
density matrix `ρ`, and local POVMs `M i q_i` such that
$(P(a \mid q)).\mathrm{toReal} = \mathrm{Re}\,\mathrm{Tr}((\bigotimes_i M^i_{q_i, a_i}) \rho)$. -/
def IsQuantumCooperation [DecidableEq ι] [∀ i, Fintype (A i)]
    (P : DiscreteChannel (∀ i : ι, Q i) (∀ i : ι, A i)) : Prop :=
  ∃ (d : ι → ℕ) (ρ : Matrix (∀ i, Fin (d i)) (∀ i, Fin (d i)) ℂ)
    (M : ∀ i : ι, Q i → A i → Matrix (Fin (d i)) (Fin (d i)) ℂ),
    ρ.IsDensityMatrix ∧ (∀ i q_i, IsPOVM (M i q_i)) ∧
      ∀ q a, (P q a).toReal = RCLike.re ((Matrix.piKronecker (fun i ↦ M i (q i) (a i)) * ρ).trace)

/-- Definitional expansion of `IsQuantumCooperation`. -/
theorem isQuantumCooperation_def [DecidableEq ι] [∀ i, Fintype (A i)]
    (P : DiscreteChannel (∀ i : ι, Q i) (∀ i : ι, A i)) :
    IsQuantumCooperation P =
      (∃ (d : ι → ℕ) (ρ : Matrix (∀ i, Fin (d i)) (∀ i, Fin (d i)) ℂ)
        (M : ∀ i : ι, Q i → A i → Matrix (Fin (d i)) (Fin (d i)) ℂ),
        ρ.IsDensityMatrix ∧ (∀ i q_i, IsPOVM (M i q_i)) ∧
          ∀ q a, (P q a).toReal =
            RCLike.re ((Matrix.piKronecker (fun i ↦ M i (q i) (a i)) * ρ).trace)) := rfl

/-- Equivalence characterization of `IsQuantumCooperation`. -/
@[simp, grind =]
theorem isQuantumCooperation_iff [DecidableEq ι] [∀ i, Fintype (A i)]
    {P : DiscreteChannel (∀ i : ι, Q i) (∀ i : ι, A i)} :
    IsQuantumCooperation P ↔
      (∃ (d : ι → ℕ) (ρ : Matrix (∀ i, Fin (d i)) (∀ i, Fin (d i)) ℂ)
        (M : ∀ i : ι, Q i → A i → Matrix (Fin (d i)) (Fin (d i)) ℂ),
        ρ.IsDensityMatrix ∧ (∀ i q_i, IsPOVM (M i q_i)) ∧
          ∀ q a, (P q a).toReal =
            RCLike.re ((Matrix.piKronecker (fun i ↦ M i (q i) (a i)) * ρ).trace)) := Iff.rfl

/-- The set $\mathcal{E}^r$ of multipartite conditional distributions belonging to cooperation
class `r : CooperationType`. -/
def cooperationSet [DecidableEq ι] [∀ i, Fintype (A i)] (r : CooperationType) :
    Set (DiscreteChannel (∀ i : ι, Q i) (∀ i : ι, A i)) :=
  match r with
  | .classical => {P | IsClassicalCooperation P}
  | .quantum => {P | IsQuantumCooperation P}
  | .noSignaling => {P | IsNoSignalingCooperation P}

/-- Definitional expansion of `cooperationSet`. -/
theorem cooperationSet_def [DecidableEq ι] [∀ i, Fintype (A i)] (r : CooperationType) :
    cooperationSet (Q := Q) (A := A) r = match r with
      | .classical => {P | IsClassicalCooperation P}
      | .quantum => {P | IsQuantumCooperation P}
      | .noSignaling => {P | IsNoSignalingCooperation P} := rfl

/-- `cooperationSet .classical` is `{P | IsClassicalCooperation P}`. -/
@[simp, grind =] theorem cooperationSet_classical [DecidableEq ι] [∀ i, Fintype (A i)] :
    cooperationSet (Q := Q) (A := A) .classical = {P | IsClassicalCooperation P} := rfl
/-- `cooperationSet .quantum` is `{P | IsQuantumCooperation P}`. -/
@[simp, grind =] theorem cooperationSet_quantum [DecidableEq ι] [∀ i, Fintype (A i)] :
    cooperationSet (Q := Q) (A := A) .quantum = {P | IsQuantumCooperation P} := rfl
/-- `cooperationSet .noSignaling` is `{P | IsNoSignalingCooperation P}`. -/
@[simp, grind =] theorem cooperationSet_noSignaling [DecidableEq ι] [∀ i, Fintype (A i)] :
    cooperationSet (Q := Q) (A := A) .noSignaling = {P | IsNoSignalingCooperation P} := rfl
/-- Membership in `cooperationSet .classical` is `IsClassicalCooperation`. -/
theorem mem_cooperationSet_classical_iff [DecidableEq ι] [∀ i, Fintype (A i)]
    {P : DiscreteChannel (∀ i : ι, Q i) (∀ i : ι, A i)} :
    P ∈ cooperationSet .classical ↔ IsClassicalCooperation P := Iff.rfl
/-- Membership in `cooperationSet .quantum` is `IsQuantumCooperation`. -/
theorem mem_cooperationSet_quantum_iff [DecidableEq ι] [∀ i, Fintype (A i)]
    {P : DiscreteChannel (∀ i : ι, Q i) (∀ i : ι, A i)} :
    P ∈ cooperationSet .quantum ↔ IsQuantumCooperation P := Iff.rfl
/-- Membership in `cooperationSet .noSignaling` is `IsNoSignalingCooperation`. -/
theorem mem_cooperationSet_noSignaling_iff [DecidableEq ι] [∀ i, Fintype (A i)]
    {P : DiscreteChannel (∀ i : ι, Q i) (∀ i : ι, A i)} :
    P ∈ cooperationSet .noSignaling ↔ IsNoSignalingCooperation P := Iff.rfl

/-! ### 2. General inclusion hierarchy $\mathcal{E}^{\mathrm{C}} \subseteq \mathcal{E}^{\mathrm{Q}}
\subseteq \mathcal{E}^{\mathrm{NS}}$ -/

private lemma posSemidef_single_self {n : Type*} [Finite n] [DecidableEq n] (i : n) :
    (Matrix.single i i (1 : ℂ)).PosSemidef := by
  cases nonempty_fintype n
  have hsq : (Matrix.single i i (1 : ℂ))ᴴ * Matrix.single i i (1 : ℂ) =
      Matrix.single i i (1 : ℂ) := by
    ext a b
    rw [Matrix.mul_apply, Fintype.sum_eq_single i]
    · by_cases ha : i = a <;> by_cases hb : i = b <;> simp [Matrix.single, ha, hb]
    · intro j hj; simp [Matrix.single, hj.symm]
  rw [← hsq]
  exact Matrix.posSemidef_conjTranspose_mul_self _

private lemma posSemidef_diagonal_ofReal_nonneg {n : Type*} [Finite n] [DecidableEq n]
    {w : n → ℝ} (hw : ∀ i, 0 ≤ w i) :
    (Matrix.diagonal fun i ↦ (w i : ℂ)).PosSemidef := by
  cases nonempty_fintype n
  let B : Matrix n n ℂ := Matrix.diagonal fun i ↦ ((Real.sqrt (w i) : ℝ) : ℂ)
  have hsq : Bᴴ * B = Matrix.diagonal fun i ↦ (w i : ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [B, ← Complex.ofReal_mul, Real.mul_self_sqrt (hw i)]
    · simp [B, hij]
  rw [← hsq]
  exact Matrix.posSemidef_conjTranspose_mul_self B

/-- Every classical cooperation is a quantum cooperation, realized via a diagonal separable density
matrix and diagonal local POVMs. -/
theorem IsClassicalCooperation.isQuantumCooperation [DecidableEq ι] [∀ i, Fintype (A i)]
    {P : DiscreteChannel (∀ i : ι, Q i) (∀ i : ι, A i)} (hP : IsClassicalCooperation P) :
    IsQuantumCooperation P := by
  classical
  rcases hP with ⟨m, pV, loc, hP⟩
  let d : ι → ℕ := fun _ ↦ m
  let ρ : Matrix (∀ _ : ι, Fin m) (∀ _ : ι, Fin m) ℂ :=
    ∑ v : Fin m, ((pV v).toReal : ℂ) • Matrix.single (fun _ ↦ v) (fun _ ↦ v) (1 : ℂ)
  let M : ∀ i : ι, Q i → A i → Matrix (Fin m) (Fin m) ℂ :=
    fun i q_i a_i ↦ Matrix.diagonal fun v : Fin m ↦ ((loc i q_i v a_i).toReal : ℂ)
  refine ⟨d, ρ, M, Matrix.isDensityMatrix_iff.mpr ⟨posSemidef_sum _ fun v _ ↦
    (posSemidef_single_self (fun _ ↦ v)).smul
      (by simp [ENNReal.toReal_nonneg]), ?_⟩, ?_, ?_⟩
  · simp only [ρ, trace_sum, trace_smul, Matrix.trace_single_eq_same, smul_eq_mul, mul_one,
      ← Complex.ofReal_sum, pV.sum_toReal_eq_one, Complex.ofReal_one]
  · intro i q_i
    refine ⟨fun a_i ↦ posSemidef_diagonal_ofReal_nonneg fun v ↦ ENNReal.toReal_nonneg, ?_⟩
    ext u v
    by_cases huv : u = v
    · subst huv; simp [M, Matrix.sum_apply, ← Complex.ofReal_sum, (loc i q_i u).sum_toReal_eq_one]
    · simp [M, Matrix.sum_apply, huv]
  · intro q a
    have htr_single : ∀ (N : Matrix (∀ _ : ι, Fin m) (∀ _ : ι, Fin m) ℂ) (v : Fin m),
        (N * Matrix.single (fun _ ↦ v) (fun _ ↦ v) (1 : ℂ)).trace =
          N (fun _ ↦ v) (fun _ ↦ v) := fun N v ↦ by
      rw [Matrix.trace, Fintype.sum_eq_single (fun _ ↦ v)]
      · rw [Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_eq_single (fun _ ↦ v)]
        · simp [Matrix.single]
        · intro τ hτ; simp [Matrix.single, hτ.symm]
      · intro σ hσ
        rw [Matrix.diag_apply, Matrix.mul_apply]
        exact Finset.sum_eq_zero fun τ _ ↦ by simp [Matrix.single, hσ.symm]
    have hdiag : ∀ v : Fin m,
        Matrix.piKronecker (fun i ↦ M i (q i) (a i)) (fun _ ↦ v) (fun _ ↦ v) =
          ∏ i : ι, ((loc i (q i) v (a i)).toReal : ℂ) := fun v ↦ by simp [M]
    have htr_ρ : ((Matrix.piKronecker (fun i ↦ M i (q i) (a i)) * ρ).trace) =
        ((∑ v : Fin m, (pV v).toReal * ∏ i : ι, (loc i (q i) v (a i)).toReal : ℝ) : ℂ) := by
      simp only [ρ, Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul, htr_single, hdiag,
        smul_eq_mul, ← Complex.ofReal_prod, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
    have htr_ρ' : RCLike.re ((Matrix.piKronecker (fun i ↦ M i (q i) (a i)) * ρ).trace) =
        ∑ v : Fin m, (pV v).toReal * ∏ i : ι, (loc i (q i) v (a i)).toReal := by
      rw [htr_ρ, RCLike.re_eq_complex_re, Complex.ofReal_re]
    rw [htr_ρ', hP q a, ENNReal.toReal_sum fun v _ ↦ ENNReal.mul_ne_top (pV.apply_ne_top v)
      (ENNReal.prod_ne_top fun i _ ↦ (loc i (q i) v).apply_ne_top (a i))]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [ENNReal.toReal_mul, ENNReal.toReal_prod]

/-- Every quantum cooperation is a no-signaling cooperation, since summing local POVM elements
over all outcomes at remote sites $j \neq i$ yields the identity operator $I_j$. -/
theorem IsQuantumCooperation.isNoSignalingCooperation [DecidableEq ι] [∀ i, Fintype (A i)]
    {P : DiscreteChannel (∀ i : ι, Q i) (∀ i : ι, A i)} (hP : IsQuantumCooperation P) :
    IsNoSignalingCooperation P := by
  classical
  rcases hP with ⟨d, ρ, M, -, hM, hP⟩
  intro i q q' hqq'
  ext a₀
  refine (ENNReal.toReal_eq_toReal_iff'
    (((P q).map (fun a ↦ a i)).apply_ne_top a₀)
    (((P q').map (fun a ↦ a i)).apply_ne_top a₀)).mp ?_
  have hmarg : ∀ r : ∀ j, Q j,
      (((P r).map (fun a ↦ a i)) a₀).toReal =
        RCLike.re ((Matrix.subsystemLift i (M i (r i) a₀) * ρ).trace) := fun r ↦ by
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum fun a _ ↦ by split_ifs <;> simp [(P r).apply_ne_top a]]
    simp_rw [apply_ite ENNReal.toReal, ENNReal.toReal_zero, hP r]
    have hsum_mat :
        (∑ a : ∀ j, A j,
          if a₀ = a i then Matrix.piKronecker (fun j ↦ M j (r j) (a j)) else 0) =
          Matrix.subsystemLift i (M i (r i) a₀) := by
      ext σ τ
      rw [Matrix.sum_apply, Matrix.subsystemLift_apply]
      have hfactor :
          (∑ a : ∀ j, A j,
            (if a₀ = a i then Matrix.piKronecker (fun j ↦ M j (r j) (a j)) else 0) σ τ) =
            ∏ j : ι, ∑ a_j : A j,
              if hji : j = i then
                if a₀ = hji ▸ a_j then M j (r j) a_j (σ j) (τ j) else 0
              else M j (r j) a_j (σ j) (τ j) := by
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        by_cases hai : a₀ = a i
        · simp only [hai, ↓reduceIte, Matrix.piKronecker_apply]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          by_cases hji : j = i
          · subst hji; simp [hai.symm]
          · simp [hji]
        · simp only [hai, ↓reduceIte, Matrix.zero_apply]
          exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hai])).symm
      rw [hfactor]
      by_cases hcond : ∀ j, j ≠ i → σ j = τ j
      · simp only [eq_true hcond, ↓reduceIte]
        rw [Fintype.prod_eq_mul_prod_subtype_ne _ i]
        have hi : (∑ a_i : A i,
            if h : i = i then if a₀ = h ▸ a_i then M i (r i) a_i (σ i) (τ i) else 0
            else M i (r i) a_i (σ i) (τ i)) = M i (r i) a₀ (σ i) (τ i) := by
          rw [Finset.sum_eq_single a₀]
          · simp
          · intro a' _ ha'; simp [ha'.symm]
          · intro h; exact False.elim (h (Finset.mem_univ a₀))
        have hne : (∏ j : {j : ι // j ≠ i},
            ∑ a_j : A j.1,
              if hji : j.1 = i then
                if a₀ = hji ▸ a_j then M j.1 (r j.1) a_j (σ j.1) (τ j.1) else 0
              else M j.1 (r j.1) a_j (σ j.1) (τ j.1)) = 1 := by
          refine Finset.prod_eq_one fun j _ ↦ ?_
          simp only [j.2, ↓reduceDIte, ← Matrix.sum_apply, (hM j.1 (r j.1)).2,
            Matrix.one_apply, hcond j.1 j.2, ↓reduceIte]
        rw [hi, hne, mul_one]
      · simp only [eq_false hcond, ↓reduceIte]
        push Not at hcond
        rcases hcond with ⟨j₀, hj₀, hστ⟩
        refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        simp only [hj₀, ↓reduceDIte, ← Matrix.sum_apply, (hM j₀ (r j₀)).2,
          Matrix.one_apply, hστ, ↓reduceIte]
    have hre :
        (∑ a : ∀ j, A j,
          if a₀ = a i then
            RCLike.re ((Matrix.piKronecker (fun j ↦ M j (r j) (a j)) * ρ).trace)
          else 0) =
          RCLike.re (((∑ a : ∀ j, A j,
            if a₀ = a i then Matrix.piKronecker (fun j ↦ M j (r j) (a j)) else 0) * ρ).trace) := by
      rw [Finset.sum_mul, trace_sum, map_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      split_ifs <;> simp
    have hre' : (∑ a : ∀ j, A j, if a₀ = a i then
        RCLike.re ((Matrix.piKronecker (fun j ↦ M j (r j) (a j)) * ρ).trace) else 0) =
        RCLike.re ((Matrix.subsystemLift i (M i (r i) a₀) * ρ).trace) :=
      hre.trans (congrArg (fun X ↦ RCLike.re (X * ρ).trace) hsum_mat)
    exact hre'
  rw [hmarg q, hmarg q', hqq']

/-- The set of classical cooperations is contained in the set of quantum cooperations:
$\mathcal{E}^{\mathrm{C}} \subseteq \mathcal{E}^{\mathrm{Q}}$. -/
theorem cooperationSet_classical_subset_quantum [DecidableEq ι] [∀ i, Fintype (A i)] :
    cooperationSet (ι := ι) (Q := Q) (A := A) .classical ⊆ cooperationSet .quantum :=
  fun _ hP ↦ hP.isQuantumCooperation

/-- The set of quantum cooperations is contained in the set of no-signaling cooperations:
$\mathcal{E}^{\mathrm{Q}} \subseteq \mathcal{E}^{\mathrm{NS}}$. -/
theorem cooperationSet_quantum_subset_noSignaling [DecidableEq ι] [∀ i, Fintype (A i)] :
    cooperationSet (ι := ι) (Q := Q) (A := A) .quantum ⊆ cooperationSet .noSignaling :=
  fun _ hP ↦ hP.isNoSignalingCooperation

/-- `cooperationSet` is monotone along `.classical ≤ .quantum ≤ .noSignaling`. -/
theorem cooperationSet_mono [DecidableEq ι] [∀ i, Fintype (A i)] :
    Monotone (cooperationSet (ι := ι) (Q := Q) (A := A)) := by
  intro r₁ r₂ hle
  cases r₁ <;> cases r₂
  · exact Subset.rfl
  · exact cooperationSet_classical_subset_quantum
  · exact cooperationSet_classical_subset_quantum.trans cooperationSet_quantum_subset_noSignaling
  · exact absurd hle (by decide)
  · exact Subset.rfl
  · exact cooperationSet_quantum_subset_noSignaling
  · exact absurd hle (by decide)
  · exact absurd hle (by decide)
  · exact Subset.rfl

end CooperationDefs

end Papers.arxiv_2509_08219

end
