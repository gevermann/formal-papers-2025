module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dahoon Lee, Chenglin Fan, Euiwoong Lee,
   "1.64-Approximation for Chromatic Correlation Clustering via Chromatic Cluster LP",
   arXiv:2507.15417, https://arxiv.org/abs/2507.15417. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15417.LocalPseudoDist
public import CslibFrontier.Probability.MutualInformation
import CslibFrontier.Probability.Conditioning
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.Entropy
import CslibFrontier.Probability.Product
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Raghavendra–Tan Global Correlation Rounding (`main.tex:885-893`)

This module provides a self-contained proof (under standard Lean axioms, built on
`CslibFrontier.Probability.{MutualInformation,Divergence,Product,Conditioning}`) of the
Raghavendra–Tan (2012) correlation-rounding lemma (Chromatic Extension of Lemma 16 of Cao et al.
2024, `main.tex:885-893`) for Dahoon Lee, Chenglin Fan, and Euiwoong Lee, *1.64-Approximation
for Chromatic Correlation Clustering via Chromatic Cluster LP* (`arXiv:2507.15417`):

- `two_mul_cov_sq_le_log_two_mul_mutualInfo`: Pinsker + mutual information correlation bound for
  `Bool × Bool`.
- `condMutualInfo_eq_sum_mutualInfo` and `sum_condMutualInfo_prefix_le_one`: chain-rule
  telescoping of conditional mutual information across `k` seed variables.
- `seededRounding` and `raghavendraTan_exists`: given a degree-`d` atom-consistent
  `LocalPseudoDist V d` (with `k ≥ 1`, `k + 1 ≤ d`, `K_u ∈ Φ^p.clusters`, and a union of atoms `U`
  disjoint from `K_u`), constructs a distribution `μ : PMF (Finset V)` (via an optimal seed tuple
  `σ : Fin t → V` of length `t < k`) such that:
  1. every `C ∈ μ.support` is a union of atoms of `Φ^p` with `K_u ⊆ C ⊆ K_u ∪ U`,
  2. `Pr[v ∈ C] = y.val {v}` for all `v ∈ V`,
  3. `(1 / |U|²) ∑_{v ∈ U} ∑_{w ∈ U} |Pr[v, w ∈ C] - y.val {v, w}| ≤ √(Real.log 2 / (2 * k))`.
-/

public section

namespace Papers.arxiv_2507_15417

open scoped ENNReal NNReal
open Cslib.Probability.PMF

/-! ### Information-theoretic toolkit: Pinsker, conditioning, and chain rule -/

/-- Covariance-to-mutual-information bound for `Bool × Bool` via Pinsker's inequality:
`2 * |Pr[X=1, Y=1] - Pr[X=1] Pr[Y=1]|² ≤ (log 2) * I(X; Y)`. -/
theorem two_mul_cov_sq_le_log_two_mul_mutualInfo (joint : PMF (Bool × Bool)) :
    2 * ((joint (true, true)).toReal -
      ((joint.map Prod.fst) true).toReal * ((joint.map Prod.snd) true).toReal) ^ 2 ≤
      Real.log 2 * mutualInfo joint := by
  let q : PMF (Bool × Bool) := (joint.map Prod.fst).bind fun a ↦ (joint.map Prod.snd).map (a, ·)
  have hcov_le_dist : |(joint (true, true)).toReal -
      ((joint.map Prod.fst) true).toReal * ((joint.map Prod.snd) true).toReal| ≤ dist joint q := by
    let score : Bool × Bool → ℝ := fun x ↦ if x = (true, true) then 1 / 2 else -(1 / 2)
    have hbound : ∀ x : Bool × Bool, |score x| ≤ 1 / 2 := by
      intro x; dsimp [score]; split_ifs <;> norm_num
    have hscore_eval : ∀ p : PMF (Bool × Bool),
        (∑ x : Bool × Bool, (p x).toReal * score x) = (p (true, true)).toReal - 1 / 2 := by
      intro p
      have htot := Cslib.Probability.PMF.sum_toReal p
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, score] at htot ⊢
      norm_num
      linarith
    have hq_tt : (q (true, true)).toReal =
        ((joint.map Prod.fst) true).toReal * ((joint.map Prod.snd) true).toReal := by
      have hq_eq : q (true, true) = (joint.map Prod.fst) true * (joint.map Prod.snd) true :=
        bind_map_prodMk_apply (joint.map Prod.fst) (fun _ ↦ joint.map Prod.snd) (true, true)
      rw [hq_eq, ENNReal.toReal_mul]
    have habs := abs_sum_mul_sub_le joint q score hbound
    rw [hscore_eval joint, hscore_eval q, hq_tt] at habs
    have hsub : (joint (true, true)).toReal - 1 / 2 -
        (((joint.map Prod.fst) true).toReal * ((joint.map Prod.snd) true).toReal - 1 / 2) =
        (joint (true, true)).toReal -
          ((joint.map Prod.fst) true).toReal * ((joint.map Prod.snd) true).toReal := by ring
    rw [hsub] at habs
    linarith
  have hpinsker : 2 * dist joint q ^ 2 ≤ Real.log 2 * mutualInfo joint := by
    let : MeasurableSpace Bool := ⊤
    have h1 := two_mul_dist_sq_le_sum_mul_log_div (support_subset_bind_map_prodMk joint)
    have h2 := entropy_map_fst_add_entropy_map_snd_sub_entropy joint
    rw [← toMeasure_bind_pair, toReal_klDiv_toMeasure (support_subset_bind_map_prodMk joint)] at h2
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hmi_def : mutualInfo joint =
        entropy (joint.map Prod.fst) + entropy (joint.map Prod.snd) - entropy joint := by
      have h := mutualInfo_map joint Prod.fst Prod.snd
      have hfn : (fun ω : Bool × Bool ↦ (ω.1, ω.2)) = id := funext fun ⟨_, _⟩ ↦ rfl
      rwa [hfn, PMF.map_id] at h
    rw [hmi_def, h2, mul_div_cancel₀ _ hlog2.ne']
    exact h1
  have hsq : ((joint (true, true)).toReal -
      ((joint.map Prod.fst) true).toReal * ((joint.map Prod.snd) true).toReal) ^ 2 ≤
      dist joint q ^ 2 := by
    rw [← sq_abs]
    exact sq_le_sq' (by linarith [abs_nonneg ((joint (true, true)).toReal -
      ((joint.map Prod.fst) true).toReal * ((joint.map Prod.snd) true).toReal)]) hcov_le_dist
  linarith

/-- Conditional mutual information equals the expected conditional mutual information given the
first coordinate (`γ`). -/
theorem condMutualInfo_eq_sum_mutualInfo {γ : Type*} [Fintype γ] (ν : PMF (γ × Bool × Bool)) :
    condMutualInfo ν =
      ∑ c : γ, ((ν.map Prod.fst) c).toReal * mutualInfo (conditionalSnd ν c) := by
  classical
  have h1 := entropy_map_prodMk_eq_add_sum ν Prod.fst (fun ω ↦ ω.2.1)
  have h2 := entropy_map_prodMk_eq_add_sum ν Prod.fst (fun ω ↦ ω.2.2)
  have h12 := entropy_map_prodMk_eq_add_sum ν Prod.fst (fun ω ↦ ω.2)
  have hcond_eq : ∀ c : γ, (ν.map Prod.fst) c ≠ 0 →
      (conditionalSnd (ν.map fun ω ↦ (ω.1, ω)) c).map Prod.snd = conditionalSnd ν c := by
    intro c hc
    ext x
    rw [PMF.map_apply, tsum_fintype,
      conditionalSnd_apply ν c ((PMF.mem_support_iff _ _).2 hc) x]
    trans (∑ ω : γ × Bool × Bool, if ω = (c, x) then ν (c, x) / (ν.map Prod.fst) c else 0)
    · refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [conditionalSnd_map_prodMk_apply ν Prod.fst hc ω]
      rcases ω with ⟨c', x'⟩
      by_cases hx : x = x' <;> by_cases hc' : c' = c
      · subst hx; subst hc'; simp
      · subst hx; simp [hc']
      · subst hc'; simp [hx, Ne.symm hx]
      · simp [hx, hc']
    · simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hterm : ∀ c : γ,
      ((ν.map Prod.fst) c).toReal * mutualInfo (conditionalSnd ν c) =
      ((ν.map Prod.fst) c).toReal *
        entropy ((conditionalSnd (ν.map fun ω ↦ (ω.1, ω)) c).map fun ω ↦ ω.2.1) +
      ((ν.map Prod.fst) c).toReal *
        entropy ((conditionalSnd (ν.map fun ω ↦ (ω.1, ω)) c).map fun ω ↦ ω.2.2) -
      ((ν.map Prod.fst) c).toReal *
        entropy ((conditionalSnd (ν.map fun ω ↦ (ω.1, ω)) c).map fun ω ↦ ω.2) := by
    intro c
    by_cases hc : (ν.map Prod.fst) c = 0
    · simp [hc]
    · have hceq := hcond_eq c hc
      have hmi_c : mutualInfo (conditionalSnd ν c) =
          entropy ((conditionalSnd ν c).map Prod.fst) +
          entropy ((conditionalSnd ν c).map Prod.snd) - entropy (conditionalSnd ν c) := by
        have h := mutualInfo_map (conditionalSnd ν c) Prod.fst Prod.snd
        have hfn : (fun ω : Bool × Bool ↦ (ω.1, ω.2)) = id := funext fun ⟨_, _⟩ ↦ rfl
        rwa [hfn, PMF.map_id] at h
      rw [hmi_c, ← hceq, PMF.map_comp, PMF.map_comp]
      have hf1 : Prod.fst ∘ Prod.snd = (fun ω : γ × Bool × Bool ↦ ω.2.1) := rfl
      have hf2 : Prod.snd ∘ Prod.snd = (fun ω : γ × Bool × Bool ↦ ω.2.2) := rfl
      rw [hf1, hf2]
      ring
  have hmap12 : (ν.map fun ω ↦ (ω.1, ω.2)) = ν := by
    have hfn : (fun ω : γ × Bool × Bool ↦ (ω.1, ω.2)) = id := funext fun ⟨_, _⟩ ↦ rfl
    rw [hfn, PMF.map_id]
  rw [hmap12] at h12
  have hcmi : condMutualInfo ν =
      entropy (ν.map fun ω ↦ (ω.1, ω.2.1)) + entropy (ν.map fun ω ↦ (ω.1, ω.2.2)) -
        entropy ν - entropy (ν.map Prod.fst) := by
    have h := condMutualInfo_map ν Prod.fst (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)
    have hfn : (fun ω : γ × Bool × Bool ↦ (ω.1, ω.2.1, ω.2.2)) = id :=
      funext fun ⟨_, _, _⟩ ↦ rfl
    rwa [hfn, PMF.map_id] at h
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  linarith

/-- Chain-rule telescoping across `k` seed bits:
`∑_{t < k} I(X_t; Y | X_0, ..., X_{t-1}) = I(X_0, ..., X_{k-1}; Y) ≤ 1`. -/
theorem sum_condMutualInfo_prefix_le_one {k : ℕ} (ν : PMF ((Fin k → Bool) × Bool)) :
    ∑ t : Fin k,
      condMutualInfo (ν.map fun ω ↦
        ((fun i : Fin t.1 ↦ ω.1 ⟨i.1, lt_trans i.2 t.2⟩), ω.1 t, ω.2)) ≤ 1 := by
  have htel : ∀ (m : ℕ) (hm : m ≤ k),
      mutualInfo (ν.map fun ω ↦ ((fun i : Fin m ↦ ω.1 ⟨i.1, lt_of_lt_of_le i.2 hm⟩), ω.2)) =
      ∑ t : Fin m,
        condMutualInfo (ν.map fun ω ↦
          ((fun i : Fin t.1 ↦ ω.1 ⟨i.1, lt_of_lt_of_le (lt_trans i.2 t.2) hm⟩),
            ω.1 ⟨t.1, lt_of_lt_of_le t.2 hm⟩, ω.2)) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      rw [mutualInfo_map]
      have hH0 : entropy (ν.map fun ω ↦
          (fun i : Fin 0 ↦ ω.1 ⟨i.1, lt_of_lt_of_le i.2 (Nat.zero_le k)⟩)) = 0 :=
        entropy_eq_zero_of_subsingleton_support _ Set.subsingleton_of_subsingleton
      have hHeq : entropy (ν.map fun ω ↦
          ((fun i : Fin 0 ↦ ω.1 ⟨i.1, lt_of_lt_of_le i.2 (Nat.zero_le k)⟩), ω.2)) =
          entropy (ν.map Prod.snd) := by
        refine entropy_map_eq_of_comp ν (F := Prod.snd)
          (e := fun b ↦ (Fin.elim0, b)) (fun _ _ h ↦ congrArg Prod.snd h) ?_
        intro ω _
        exact Prod.ext (funext fun i ↦ Fin.elim0 i) rfl
      rw [hH0, hHeq]
      ring
    | succ m ih =>
      intro hms
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [← ih (Nat.le_of_succ_le hms)]
      let e : (Fin m → Bool) × Bool → (Fin (m + 1) → Bool) :=
        fun p i ↦ if hi : i.1 < m then p.1 ⟨i.1, hi⟩ else p.2
      have he_inj : Function.Injective e := by
        intro p₁ p₂ h
        refine Prod.ext (funext fun i ↦ ?_) ?_
        · have := congrFun h ⟨i.1, Nat.lt_succ_of_lt i.2⟩
          simpa [e, i.2] using this
        · have := congrFun h ⟨m, Nat.lt_succ_self m⟩
          simpa [e] using this
      have hcongr : mutualInfo (ν.map fun ω ↦
            ((fun i : Fin (m + 1) ↦ ω.1 ⟨i.1, lt_of_lt_of_le i.2 hms⟩), ω.2)) =
          mutualInfo (ν.map fun ω ↦
            (((fun i : Fin m ↦ ω.1 ⟨i.1, lt_of_lt_of_le (Nat.lt_succ_of_lt i.2) hms⟩),
              ω.1 ⟨m, hms⟩), ω.2)) := by
        rw [mutualInfo_map, mutualInfo_map]
        have h1 := entropy_map_eq_of_comp ν
          (F := fun ω ↦
            ((fun i : Fin m ↦ ω.1 ⟨i.1, lt_of_lt_of_le (Nat.lt_succ_of_lt i.2) hms⟩),
              ω.1 ⟨m, hms⟩))
          (G := fun ω ↦ (fun i : Fin (m + 1) ↦ ω.1 ⟨i.1, lt_of_lt_of_le i.2 hms⟩))
          he_inj (fun ω _ ↦ funext fun i ↦ by
            dsimp only [e]
            by_cases hi : i.1 < m
            · simp [hi]
            · have him : i.1 = m := by omega
              simp only [hi, ↓reduceDIte]
              exact congrArg ω.1 (Fin.ext him))
        have h2 := entropy_map_eq_of_comp ν
          (F := fun ω ↦
            (((fun i : Fin m ↦ ω.1 ⟨i.1, lt_of_lt_of_le (Nat.lt_succ_of_lt i.2) hms⟩),
              ω.1 ⟨m, hms⟩), ω.2))
          (G := fun ω ↦ ((fun i : Fin (m + 1) ↦ ω.1 ⟨i.1, lt_of_lt_of_le i.2 hms⟩), ω.2))
          (he_inj.prodMap Function.injective_id) (fun ω _ ↦ Prod.ext (funext fun i ↦ by
            dsimp only [Prod.map, e]
            by_cases hi : i.1 < m
            · simp [hi]
            · have him : i.1 = m := by omega
              simp only [hi, ↓reduceDIte]
              exact congrArg ω.1 (Fin.ext him)) rfl)
        rw [h1, h2]
      rw [hcongr]
      exact mutualInfo_map_prodMk_eq_add ν
        (C := fun ω ↦ fun i : Fin m ↦ ω.1 ⟨i.1, lt_of_lt_of_le (Nat.lt_succ_of_lt i.2) hms⟩)
        (A := fun ω ↦ ω.1 ⟨m, hms⟩) (B := fun ω ↦ ω.2)
  have hfull := htel k le_rfl
  have hid : (ν.map fun ω ↦ ((fun i : Fin k ↦ ω.1 ⟨i.1, i.2⟩), ω.2)) = ν := by
    have hfn : (fun ω : (Fin k → Bool) × Bool ↦ ((fun i : Fin k ↦ ω.1 ⟨i.1, i.2⟩), ω.2)) = id :=
      funext fun ω ↦ Prod.ext (funext fun i ↦ rfl) rfl
    rw [hfn, PMF.map_id]
  rw [hid] at hfull
  rw [← hfull]
  calc mutualInfo ν
      ≤ entropy (ν.map Prod.snd) := mutualInfo_le_entropy_map_snd ν
    _ ≤ Real.logb 2 (Finset.univ : Finset Bool).card :=
        entropy_le_logb_card_of_support_subset _ (fun _ _ ↦ Finset.mem_univ _)
    _ = 1 := by
        have hcard : (Finset.univ : Finset Bool).card = 2 := by decide
        rw [hcard, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num)]

/-! ### Seeded atom-preserving rounding and Raghavendra–Tan (Lemma 16 extension) -/

section SeededRounding

variable {V L : Type*} [Fintype V] [DecidableEq V] [DecidableEq L]

/-- Append one vertex `v` to a `t`-tuple `σ : Fin t → V`. -/
def appendVertex {t : ℕ} (σ : Fin t → V) (v : V) : Fin (t + 1) → V :=
  Fin.snoc σ v

/-- Append two vertices `v, w` to a `t`-tuple `σ : Fin t → V`. -/
def appendPair {t : ℕ} (σ : Fin t → V) (v w : V) : Fin (t + 2) → V :=
  Fin.snoc (Fin.snoc σ v) w

/-- Conditional inclusion probability of vertex `v` given seed tuple `σ` and assignment `α`. -/
private noncomputable def condProbVertex {d t : ℕ} (y : LocalPseudoDist V d)
    (σ : Fin t → V) (ht : t + 1 ≤ d) (v : V) (α : Fin t → Bool) : ℝ :=
  let joint : PMF ((Fin t → Bool) × Bool) :=
    (localDistTuple y (appendVertex σ v) ht).map fun β ↦ (Fin.init β, β (Fin.last t))
  (conditionalSnd joint α true).toReal

/-- `condProbVertex` lies in `[0, 1]`. -/
private theorem condProbVertex_mem_Icc {d t : ℕ} (y : LocalPseudoDist V d)
    (σ : Fin t → V) (ht : t + 1 ≤ d) (v : V) (α : Fin t → Bool) :
    condProbVertex y σ ht v α ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨ENNReal.toReal_nonneg,
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)⟩

/-- Seeded atom-preserving rounding distribution (`main.tex:885-893`): samples a seed assignment
`α ~ localDistTuple y σ`, then independently includes each atom `K ⊆ U` with probability
`condProbVertex y σ (rep K) α`, always including `K_u` and excluding atoms outside `K_u ∪ U`. -/
noncomputable def seededRounding {d t : ℕ} (y : LocalPseudoDist V d)
    (Φp : ChromaticClustering V L) (Ku U : Finset V)
    (σ : Fin t → V) (ht : t + 1 ≤ d) : PMF (Finset V) :=
  (localDistTuple y σ (Nat.le_of_succ_le ht)).bind fun α ↦
    (Cslib.Probability.PMF.pi fun K : Φp.clusters ↦
      if K.1 = Ku then PMF.pure true
      else if K.1 ⊆ U then
        let rep := (Φp.nonempty_of_mem_clusters K.2).choose
        bernoulliPMF (condProbVertex y σ ht rep α)
          (condProbVertex_mem_Icc y σ ht rep α).1 (condProbVertex_mem_Icc y σ ht rep α).2
      else PMF.pure false).map fun ω ↦
        (Φp.clusters.attach.filter fun K ↦ ω K = true).biUnion fun K ↦ K.1

/-- Every cluster `C` in the support of `seededRounding` is a union of atoms of `Φp` with
`Ku ⊆ C ⊆ Ku ∪ U` (when `Ku ∈ Φp.clusters`). -/
theorem mem_support_seededRounding {d t : ℕ} (y : LocalPseudoDist V d)
    (Φp : ChromaticClustering V L) {Ku U : Finset V} (hKu : Ku ∈ Φp.clusters)
    (σ : Fin t → V) (ht : t + 1 ≤ d) {C : Finset V}
    (hC : C ∈ (seededRounding y Φp Ku U σ ht).support) :
    (∀ K ∈ Φp.clusters, (K ∩ C).Nonempty → K ⊆ C) ∧ Ku ⊆ C ∧ C ⊆ Ku ∪ U := by
  unfold seededRounding at hC
  rw [PMF.mem_support_bind_iff] at hC
  rcases hC with ⟨α, _, hC⟩
  rw [PMF.mem_support_map_iff] at hC
  rcases hC with ⟨ω, hω, rfl⟩
  rw [PMF.mem_support_iff, Cslib.Probability.PMF.pi_apply] at hω
  have hω_coord : ∀ K : Φp.clusters,
      (if K.1 = Ku then PMF.pure true
       else if K.1 ⊆ U then
         let rep := (Φp.nonempty_of_mem_clusters K.2).choose
         bernoulliPMF (condProbVertex y σ ht rep α)
           (condProbVertex_mem_Icc y σ ht rep α).1 (condProbVertex_mem_Icc y σ ht rep α).2
       else PMF.pure false) (ω K) ≠ 0 := fun K h0 ↦
    hω (Finset.prod_eq_zero (Finset.mem_univ K) h0)
  refine ⟨?_, ?_, ?_⟩
  · intro K hK ⟨x, hx⟩
    rcases Finset.mem_inter.1 hx with ⟨hxK, hxC⟩
    rcases Finset.mem_biUnion.1 hxC with ⟨K', hK', hxK'⟩
    have hKeq : K' = ⟨K, hK⟩ := by
      apply Subtype.ext
      rcases (Φp.mem_clusters_iff K).1 hK with ⟨a, rfl⟩
      rcases (Φp.mem_clusters_iff K'.1).1 K'.2 with ⟨b, hb⟩
      have h1 := Φp.clusterOf_eq_of_mem hxK
      have h2 := (Φp.clusterOf_eq_of_mem (hb.symm ▸ hxK')).trans hb
      exact h2.symm.trans h1
    intro z hzK
    exact Finset.mem_biUnion.2 ⟨K', hK', hKeq ▸ hzK⟩
  · have hKu_true : ω ⟨Ku, hKu⟩ = true := by
      have h := hω_coord ⟨Ku, hKu⟩
      simp only [↓reduceIte, PMF.pure_apply] at h
      by_contra hne
      exact h (ite_eq_right hne)
    intro x hx
    exact Finset.mem_biUnion.2
      ⟨⟨Ku, hKu⟩, Finset.mem_filter.2 ⟨Finset.mem_attach _ _, hKu_true⟩, hx⟩
  · intro x hx
    rcases Finset.mem_biUnion.1 hx with ⟨K, hK, hxK⟩
    have htrue : ω K = true := (Finset.mem_filter.1 hK).2
    by_cases h1 : K.1 = Ku
    · exact Finset.mem_union_left U (h1 ▸ hxK)
    · by_cases h2 : K.1 ⊆ U
      · exact Finset.mem_union_right Ku (h2 hxK)
      · exfalso
        have h := hω_coord K
        simp only [h1, h2, ↓reduceIte, htrue, PMF.pure_apply, Bool.true_eq_false] at h
        exact h rfl

/-- Membership `v ∈ biUnion (filter ω)` equals `ω ⟨Φp.clusterOf v, _⟩ = true`. -/
private theorem mem_biUnion_atoms_iff (Φp : ChromaticClustering V L)
    (ω : Φp.clusters → Bool) (v : V) :
    v ∈ (Φp.clusters.attach.filter fun K ↦ ω K = true).biUnion (fun K ↦ K.1) ↔
      ω ⟨Φp.clusterOf v, (Φp.mem_clusters_iff _).2 ⟨v, rfl⟩⟩ = true := by
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨K, hωK, hvK⟩
    have hKeq : K = ⟨Φp.clusterOf v, (Φp.mem_clusters_iff _).2 ⟨v, rfl⟩⟩ := by
      apply Subtype.ext
      rcases (Φp.mem_clusters_iff K.1).1 K.2 with ⟨w, hw⟩
      exact ((Φp.clusterOf_eq_of_mem (hw.symm ▸ hvK)).trans hw).symm
    exact hKeq ▸ hωK
  · intro hω
    exact ⟨⟨Φp.clusterOf v, (Φp.mem_clusters_iff _).2 ⟨v, rfl⟩⟩, hω, Φp.self_mem_clusterOf v⟩

/-- Product-Bernoulli joint probability for two distinct coordinates of `PMF.pi`. -/
private theorem pi_pair_true {ι : Type*} [Fintype ι]
    (q : ι → PMF Bool) {i j : ι} (hij : i ≠ j) :
    pmfExpect (Cslib.Probability.PMF.pi q)
      (fun ω ↦ if ω i = true ∧ ω j = true then (1 : ℝ) else 0) =
      (q i true).toReal * (q j true).toReal := by
  classical
  rw [← Cslib.Probability.PMF.pi_bind_update q i, pmfExpect_bind]
  have h1 : ∀ a : Bool,
      pmfExpect (Cslib.Probability.PMF.pi (Function.update q i (PMF.pure a)))
        (fun ω ↦ if ω i = true ∧ ω j = true then (1 : ℝ) else 0) =
      (if a = true then (1 : ℝ) else 0) * (q j true).toReal := by
    intro a
    rw [← Cslib.Probability.PMF.pi_bind_update (Function.update q i (PMF.pure a)) j, pmfExpect_bind]
    have h2 : ∀ b : Bool,
        pmfExpect (Cslib.Probability.PMF.pi
            (Function.update (Function.update q i (PMF.pure a)) j (PMF.pure b)))
          (fun ω ↦ if ω i = true ∧ ω j = true then (1 : ℝ) else 0) =
        if a = true ∧ b = true then (1 : ℝ) else 0 := by
      intro b
      have hsupp : ∀ ω ∈ (Cslib.Probability.PMF.pi
          (Function.update (Function.update q i (PMF.pure a)) j (PMF.pure b))).support,
          (if ω i = true ∧ ω j = true then (1 : ℝ) else 0) =
          if a = true ∧ b = true then (1 : ℝ) else 0 := by
        intro ω hω
        rw [PMF.mem_support_iff, Cslib.Probability.PMF.pi_apply] at hω
        have hi : Function.update (Function.update q i (PMF.pure a)) j (PMF.pure b) i (ω i) ≠ 0 :=
          fun h0 ↦ hω (Finset.prod_eq_zero (Finset.mem_univ i) h0)
        have hj : Function.update (Function.update q i (PMF.pure a)) j (PMF.pure b) j (ω j) ≠ 0 :=
          fun h0 ↦ hω (Finset.prod_eq_zero (Finset.mem_univ j) h0)
        rw [Function.update_of_ne hij, Function.update_self, PMF.pure_apply] at hi
        rw [Function.update_self, PMF.pure_apply] at hj
        have hωi : ω i = a := by by_contra hne; exact hi (ite_eq_right hne)
        have hωj : ω j = b := by by_contra hne; exact hj (ite_eq_right hne)
        rw [hωi, hωj]
      rw [pmfExpect_congr_on_support _ hsupp, pmfExpect_const]
    simp_rw [h2]
    rw [pmfExpect_eq_sum, Function.update_of_ne hij.symm]
    cases a <;> simp
  simp_rw [h1]
  rw [pmfExpect_eq_sum]
  simp

/-- Single-coordinate expectation under `PMF.pi`. -/
private theorem pi_single_true {ι : Type*} [Fintype ι]
    (q : ι → PMF Bool) (i : ι) :
    pmfExpect (Cslib.Probability.PMF.pi q) (fun ω ↦ if ω i = true then (1 : ℝ) else 0) =
      (q i true).toReal := by
  classical
  have hproj := Cslib.Probability.PMF.pi_map_eval q i
  have h1 : pmfExpect (q i) (fun b ↦ if b = true then (1 : ℝ) else 0) = (q i true).toReal := by
    rw [pmfExpect_eq_sum]; simp
  rw [← h1, ← hproj, pmfExpect_map]

/-- Exact marginal guarantee of `seededRounding`: `Pr[v ∈ C] = y.val {v}` for all `v ∈ V`. -/
theorem seededRounding_prob_mem {d t : ℕ} (y : LocalPseudoDist V d)
    (Φp : ChromaticClustering V L) (hy_atom : y.AtomConstant Φp)
    {Ku U : Finset V} (hKu : Ku ∈ Φp.clusters)
    (hKu_disj : Disjoint Ku U) (hU_union : ∀ w ∈ U, Φp.clusterOf w ⊆ U)
    (hKu_one : ∀ v ∈ Ku, y.val {v} = 1) (hout_zero : ∀ v ∉ Ku ∪ U, y.val {v} = 0)
    (σ : Fin t → V) (ht : t + 1 ≤ d) (v : V) :
    pmfExpect (seededRounding y Φp Ku U σ ht) (fun C ↦ if v ∈ C then (1 : ℝ) else 0) =
      y.val {v} := by
  let Kv : Φp.clusters := ⟨Φp.clusterOf v, (Φp.mem_clusters_iff _).2 ⟨v, rfl⟩⟩
  unfold seededRounding
  rw [pmfExpect_bind]
  have hinner : ∀ α : Fin t → Bool,
      pmfExpect ((Cslib.Probability.PMF.pi fun K : Φp.clusters ↦
        if K.1 = Ku then PMF.pure true
        else if K.1 ⊆ U then
          let rep := (Φp.nonempty_of_mem_clusters K.2).choose
          bernoulliPMF (condProbVertex y σ ht rep α)
            (condProbVertex_mem_Icc y σ ht rep α).1 (condProbVertex_mem_Icc y σ ht rep α).2
        else PMF.pure false).map fun ω ↦
          (Φp.clusters.attach.filter fun K ↦ ω K = true).biUnion fun K ↦ K.1)
        (fun C ↦ if v ∈ C then (1 : ℝ) else 0) =
      if Kv.1 = Ku then 1
      else if Kv.1 ⊆ U then condProbVertex y σ ht (Φp.nonempty_of_mem_clusters Kv.2).choose α
      else 0 := by
    intro α
    rw [pmfExpect_map]
    simp_rw [mem_biUnion_atoms_iff]
    rw [pi_single_true _ Kv]
    split_ifs <;> simp [bernoulliPMF_true_toReal]
  simp_rw [hinner]
  by_cases hvKu : v ∈ Ku
  · have hKv : Kv.1 = Ku := by
      rcases (Φp.mem_clusters_iff Ku).1 hKu with ⟨w, hw⟩
      exact (Φp.clusterOf_eq_of_mem (hw.symm ▸ hvKu)).trans hw
    simp only [hKv, ↓reduceIte, pmfExpect_const, hKu_one v hvKu]
  · by_cases hvU : v ∈ U
    · have hKv_sub : Kv.1 ⊆ U := hU_union v hvU
      have hKv_ne : Kv.1 ≠ Ku := fun heq ↦
        Finset.disjoint_left.1 hKu_disj (heq ▸ Φp.self_mem_clusterOf v) hvU
      simp only [hKv_ne, hKv_sub, ↓reduceIte]
      set rep := (Φp.nonempty_of_mem_clusters Kv.2).choose
      have hrep_atom : Φp.clusterOf rep = Φp.clusterOf v :=
        Φp.clusterOf_eq_of_mem (Φp.nonempty_of_mem_clusters Kv.2).choose_spec
      let joint : PMF ((Fin t → Bool) × Bool) :=
        (localDistTuple y (appendVertex σ rep) ht).map fun β ↦ (Fin.init β, β (Fin.last t))
      have hfst : joint.map Prod.fst = localDistTuple y σ (Nat.le_of_succ_le ht) := by
        dsimp [joint]
        rw [PMF.map_comp]
        have hcomp : (Prod.fst ∘ fun β : Fin (t + 1) → Bool ↦ (Fin.init β, β (Fin.last t))) =
            (fun β i ↦ β (Fin.castSucc i)) := rfl
        rw [hcomp, localDistTuple_map y (appendVertex σ rep) ht Fin.castSucc (Nat.le_of_succ_le ht)]
        have hsnoc : appendVertex σ rep ∘ Fin.castSucc = σ := by
          funext i; simp [appendVertex]
        rw [hsnoc]
      rw [pmfExpect_eq_sum]
      have hsum_eq : (∑ α : Fin t → Bool,
          (localDistTuple y σ (Nat.le_of_succ_le ht) α).toReal *
            condProbVertex y σ ht rep α) = (joint.map Prod.snd true).toReal := by
        rw [← hfst]
        have hpt : ∀ α : Fin t → Bool,
            ((joint.map Prod.fst) α).toReal * condProbVertex y σ ht rep α =
            (joint (α, true)).toReal := fun α ↦ by
          unfold condProbVertex
          rw [← ENNReal.toReal_mul, marginal_mul_conditionalSnd]
        simp_rw [hpt, ← ENNReal.toReal_sum (fun α _ ↦ (PMF.apply_lt_top _ _).ne)]
        congr 1
        rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        simp
      rw [hsum_eq]
      have hsnd : joint.map Prod.snd =
          (localDistTuple y (appendVertex σ rep) ht).map (fun β ↦ β (Fin.last t)) := by
        dsimp [joint]; rw [PMF.map_comp]; rfl
      rw [hsnd, localDistTuple_prob_coord y (appendVertex σ rep) ht (Fin.last t)]
      simp only [appendVertex, Fin.snoc_last]
      have h1d : ({rep} : Finset V).card ≤ d := by simp; omega
      simpa using hy_atom {rep} h1d rep (Finset.mem_singleton_self rep) v hrep_atom
    · have hKv_ne : Kv.1 ≠ Ku := fun heq ↦ hvKu (heq ▸ Φp.self_mem_clusterOf v)
      have hKv_nsub : ¬ Kv.1 ⊆ U := fun hsub ↦ hvU (hsub (Φp.self_mem_clusterOf v))
      simp only [hKv_ne, hKv_nsub, ↓reduceIte, pmfExpect_const]
      exact (hout_zero v (by simp [hvKu, hvU])).symm

/-- Conditional marginal commutation: `(conditionalSnd ν α).map Prod.fst =
conditionalSnd (ν.map (Prod.map id Prod.fst)) α` at supported `α`. -/
private theorem conditionalSnd_map_fst {γ : Type*} [Finite γ] (ν : PMF (γ × Bool × Bool))
    {α : γ} (hα : α ∈ (ν.map Prod.fst).support) :
    (conditionalSnd ν α).map Prod.fst = conditionalSnd (ν.map (Prod.map id Prod.fst)) α := by
  classical
  let := Fintype.ofFinite γ
  have hfst : (ν.map (Prod.map id Prod.fst)).map Prod.fst = ν.map Prod.fst := by
    rw [PMF.map_comp]; rfl
  have hα' : α ∈ ((ν.map (Prod.map id Prod.fst)).map Prod.fst).support := hfst.symm ▸ hα
  ext b
  rw [PMF.map_apply, tsum_fintype, conditionalSnd_apply _ _ hα', hfst]
  trans (∑ p : Bool × Bool, (if b = p.1 then ν (α, p) else 0) / (ν.map Prod.fst) α)
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [conditionalSnd_apply _ _ hα]; split_ifs <;> simp
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  congr 1
  symm
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  trans (∑ c : γ, if c = α then ∑ x : Bool × Bool, if b = x.1 then ν (α, x) else 0 else 0)
  · refine Finset.sum_congr rfl fun c _ ↦ ?_
    by_cases hc : c = α
    · subst hc; simp [Prod.map]
    · rw [ite_eq_right hc]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      simp [Prod.map, Ne.symm hc]
  · simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Conditional marginal commutation for the second boolean coordinate. -/
private theorem conditionalSnd_map_snd {γ : Type*} [Finite γ] (ν : PMF (γ × Bool × Bool))
    {α : γ} (hα : α ∈ (ν.map Prod.fst).support) :
    (conditionalSnd ν α).map Prod.snd = conditionalSnd (ν.map (Prod.map id Prod.snd)) α := by
  classical
  let := Fintype.ofFinite γ
  have hfst : (ν.map (Prod.map id Prod.snd)).map Prod.fst = ν.map Prod.fst := by
    rw [PMF.map_comp]; rfl
  have hα' : α ∈ ((ν.map (Prod.map id Prod.snd)).map Prod.fst).support := hfst.symm ▸ hα
  ext b
  rw [PMF.map_apply, tsum_fintype, conditionalSnd_apply _ _ hα', hfst]
  trans (∑ p : Bool × Bool, (if b = p.2 then ν (α, p) else 0) / (ν.map Prod.fst) α)
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [conditionalSnd_apply _ _ hα]; split_ifs <;> simp
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  congr 1
  symm
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  trans (∑ c : γ, if c = α then ∑ x : Bool × Bool, if b = x.2 then ν (α, x) else 0 else 0)
  · refine Finset.sum_congr rfl fun c _ ↦ ?_
    by_cases hc : c = α
    · subst hc; simp [Prod.map]
    · rw [ite_eq_right hc]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      simp [Prod.map, Ne.symm hc]
  · simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Pairwise correlation error bound of `seededRounding` for a fixed seed tuple `σ`
(`t + 2 ≤ d`). -/
theorem seededRounding_avg_pair_err_le {d t : ℕ} (y : LocalPseudoDist V d)
    (Φp : ChromaticClustering V L) (hy_atom : y.AtomConstant Φp)
    {Ku U : Finset V} (hKu : Ku ∈ Φp.clusters)
    (hKu_disj : Disjoint Ku U) (hU_union : ∀ w ∈ U, Φp.clusterOf w ⊆ U)
    (hU_ne : U.Nonempty)
    (hKu_one : ∀ v ∈ Ku, y.val {v} = 1) (hout_zero : ∀ v ∉ Ku ∪ U, y.val {v} = 0)
    (σ : Fin t → V) (ht2 : t + 2 ≤ d) :
    ((1 : ℝ) / ((U.card : ℝ) ^ 2)) *
      ∑ v ∈ U, ∑ w ∈ U,
        |pmfExpect (seededRounding y Φp Ku U σ (Nat.le_of_succ_le ht2))
            (fun C ↦ if v ∈ C ∧ w ∈ C then (1 : ℝ) else 0) - y.val {v, w}| ≤
      Real.sqrt ((Real.log 2 / 2) *
        (((1 : ℝ) / ((U.card : ℝ) ^ 2)) *
          ∑ v ∈ U, ∑ w ∈ U,
            condMutualInfo ((localDistTuple y (appendPair σ v w) ht2).map
              fun β ↦ (Fin.init (Fin.init β),
                β (Fin.castSucc (Fin.last t)), β (Fin.last (t + 1)))))) := by
  have ht1 : t + 1 ≤ d := Nat.le_of_succ_le ht2
  have ht0 : t ≤ d := Nat.le_of_succ_le ht1
  have hpair_sq : ∀ v ∈ U, ∀ w ∈ U,
      |pmfExpect (seededRounding y Φp Ku U σ ht1)
          (fun C ↦ if v ∈ C ∧ w ∈ C then (1 : ℝ) else 0) - y.val {v, w}| ^ 2 ≤
      (Real.log 2 / 2) *
        condMutualInfo ((localDistTuple y (appendPair σ v w) ht2).map
          fun β ↦ (Fin.init (Fin.init β),
            β (Fin.castSucc (Fin.last t)), β (Fin.last (t + 1)))) := by
    intro v hv w hw
    by_cases hsame : Φp.clusterOf v = Φp.clusterOf w
    · have heq_ind : ∀ C ∈ (seededRounding y Φp Ku U σ ht1).support,
          (if v ∈ C ∧ w ∈ C then (1 : ℝ) else 0) = if v ∈ C then (1 : ℝ) else 0 := by
        intro C hC
        unfold seededRounding at hC
        rw [PMF.mem_support_bind_iff] at hC
        rcases hC with ⟨α, _, hC⟩
        rw [PMF.mem_support_map_iff] at hC
        rcases hC with ⟨ω, _, rfl⟩
        simp only [mem_biUnion_atoms_iff, hsame, and_self]
      have hprob_eq : pmfExpect (seededRounding y Φp Ku U σ ht1)
          (fun C ↦ if v ∈ C ∧ w ∈ C then (1 : ℝ) else 0) = y.val {v, w} := by
        rw [pmfExpect_congr_on_support _ heq_ind,
          seededRounding_prob_mem y Φp hy_atom hKu hKu_disj hU_union hKu_one hout_zero σ ht1 v]
        have h2d : ({v, w} : Finset V).card ≤ d :=
          (Finset.card_le_two).trans (by omega)
        have hrep := hy_atom {v, w} h2d w (by simp) v hsame.symm
        by_cases hvw : v = w
        · subst hvw; simp
        · have her : ({v, w} : Finset V).erase w = {v} := by
            ext x
            simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hxw, rfl | rfl⟩
              · rfl
              · exact absurd rfl hxw
            · rintro rfl
              exact ⟨hvw, Or.inl rfl⟩
          rw [her, Finset.insert_eq_of_mem (Finset.mem_singleton_self v)] at hrep
          exact hrep.symm
      rw [hprob_eq, sub_self, abs_zero, sq, mul_zero]
      exact mul_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num))
        (condMutualInfo_nonneg _)
    · let Kv : Φp.clusters := ⟨Φp.clusterOf v, (Φp.mem_clusters_iff _).2 ⟨v, rfl⟩⟩
      let Kw : Φp.clusters := ⟨Φp.clusterOf w, (Φp.mem_clusters_iff _).2 ⟨w, rfl⟩⟩
      have hKvKw : Kv ≠ Kw := fun h ↦ hsame (congrArg Subtype.val h)
      have hKv_sub : Kv.1 ⊆ U := hU_union v hv
      have hKw_sub : Kw.1 ⊆ U := hU_union w hw
      have hKv_ne : Kv.1 ≠ Ku := fun heq ↦
        Finset.disjoint_left.1 hKu_disj (heq ▸ Φp.self_mem_clusterOf v) hv
      have hKw_ne : Kw.1 ≠ Ku := fun heq ↦
        Finset.disjoint_left.1 hKu_disj (heq ▸ Φp.self_mem_clusterOf w) hw
      set rv := (Φp.nonempty_of_mem_clusters Kv.2).choose
      set rw_ := (Φp.nonempty_of_mem_clusters Kw.2).choose
      have hrv : Φp.clusterOf rv = Φp.clusterOf v :=
        Φp.clusterOf_eq_of_mem (Φp.nonempty_of_mem_clusters Kv.2).choose_spec
      have hrw : Φp.clusterOf rw_ = Φp.clusterOf w :=
        Φp.clusterOf_eq_of_mem (Φp.nonempty_of_mem_clusters Kw.2).choose_spec
      have hcp_v : ∀ α, condProbVertex y σ ht1 rv α = condProbVertex y σ ht1 v α := by
        intro α
        unfold condProbVertex
        have hdist : localDistTuple y (appendVertex σ rv) ht1 =
            localDistTuple y (appendVertex σ v) ht1 :=
          localDistTuple_congr_atom hy_atom ht1 fun i ↦ by
            refine Fin.lastCases ?_ (fun j ↦ ?_) i
            · simp [appendVertex, hrv]
            · simp [appendVertex]
        rw [hdist]
      have hcp_w : ∀ α, condProbVertex y σ ht1 rw_ α = condProbVertex y σ ht1 w α := by
        intro α
        unfold condProbVertex
        have hdist : localDistTuple y (appendVertex σ rw_) ht1 =
            localDistTuple y (appendVertex σ w) ht1 :=
          localDistTuple_congr_atom hy_atom ht1 fun i ↦ by
            refine Fin.lastCases ?_ (fun j ↦ ?_) i
            · simp [appendVertex, hrw]
            · simp [appendVertex]
        rw [hdist]
      let ν : PMF ((Fin t → Bool) × Bool × Bool) :=
        (localDistTuple y (appendPair σ v w) ht2).map
          fun β ↦ (Fin.init (Fin.init β), β (Fin.castSucc (Fin.last t)), β (Fin.last (t + 1)))
      have hν_fst : ν.map Prod.fst = localDistTuple y σ ht0 := by
        dsimp [ν]; rw [PMF.map_comp]
        have hc : (Prod.fst ∘ fun β : Fin (t + 2) → Bool ↦
            (Fin.init (Fin.init β), β (Fin.castSucc (Fin.last t)), β (Fin.last (t + 1)))) =
            (fun β i ↦ β ((Fin.castSucc ∘ Fin.castSucc) i)) := rfl
        rw [hc, localDistTuple_map y (appendPair σ v w) ht2 (Fin.castSucc ∘ Fin.castSucc) ht0]
        have hfn : appendPair σ v w ∘ (Fin.castSucc ∘ Fin.castSucc) = σ := by
          funext i; simp [appendPair]
        rw [hfn]
      have hν_v : ν.map (Prod.map id Prod.fst) =
          (localDistTuple y (appendVertex σ v) ht1).map fun β ↦ (Fin.init β, β (Fin.last t)) := by
        dsimp [ν]; rw [PMF.map_comp]
        have h1 : (localDistTuple y (appendPair σ v w) ht2).map (fun β i ↦ β (Fin.castSucc i)) =
            localDistTuple y (appendVertex σ v) ht1 := by
          rw [localDistTuple_map y (appendPair σ v w) ht2 Fin.castSucc ht1]
          have hfn : appendPair σ v w ∘ Fin.castSucc = appendVertex σ v := by
            funext i; simp [appendPair, appendVertex]
          rw [hfn]
        rw [← h1, PMF.map_comp]
        rfl
      have hν_w : ν.map (Prod.map id Prod.snd) =
          (localDistTuple y (appendVertex σ w) ht1).map fun β ↦ (Fin.init β, β (Fin.last t)) := by
        dsimp [ν]; rw [PMF.map_comp]
        let g : Fin (t + 1) → Fin (t + 2) :=
          Fin.snoc (Fin.castSucc ∘ Fin.castSucc) (Fin.last (t + 1))
        have h1 : (localDistTuple y (appendPair σ v w) ht2).map (fun β i ↦ β (g i)) =
            localDistTuple y (appendVertex σ w) ht1 := by
          rw [localDistTuple_map y (appendPair σ v w) ht2 g ht1]
          have hfn : appendPair σ v w ∘ g = appendVertex σ w := by
            funext i
            refine Fin.lastCases ?_ (fun j ↦ ?_) i
            · simp [appendPair, appendVertex, g]
            · simp [appendPair, appendVertex, g]
          rw [hfn]
        rw [← h1, PMF.map_comp]
        congr 1; funext β
        refine Prod.ext (funext fun j ↦ ?_) ?_
        · simp [Function.comp_apply, Prod.map, Fin.init, g]
        · simp [Function.comp_apply, Prod.map, g]
      have hprob_alg : pmfExpect (seededRounding y Φp Ku U σ ht1)
          (fun C ↦ if v ∈ C ∧ w ∈ C then (1 : ℝ) else 0) =
          ∑ α : Fin t → Bool, ((ν.map Prod.fst) α).toReal *
            (((conditionalSnd ν α).map Prod.fst true).toReal *
             ((conditionalSnd ν α).map Prod.snd true).toReal) := by
        unfold seededRounding
        rw [pmfExpect_bind, pmfExpect_eq_sum, hν_fst]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        by_cases hα : (localDistTuple y σ ht0) α = 0
        · simp [hα]
        · have hα_supp : α ∈ (ν.map Prod.fst).support := by
            rw [hν_fst, PMF.mem_support_iff]; exact hα
          congr 1
          rw [pmfExpect_map]
          simp_rw [mem_biUnion_atoms_iff]
          rw [pi_pair_true _ hKvKw]
          simp only [hKv_ne, hKv_sub, hKw_ne, hKw_sub, ↓reduceIte, bernoulliPMF_true_toReal]
          rw [hcp_v α, hcp_w α, conditionalSnd_map_fst ν hα_supp, conditionalSnd_map_snd ν hα_supp,
            hν_v, hν_w]
          rfl
      have hprob_y : y.val {v, w} =
          ∑ α : Fin t → Bool, ((ν.map Prod.fst) α).toReal *
            (conditionalSnd ν α (true, true)).toReal := by
        have hpair_eq := localDistTuple_prob_pair y (appendPair σ v w) ht2
          (Fin.castSucc (Fin.last t)) (Fin.last (t + 1))
        have hv_at : appendPair σ v w (Fin.castSucc (Fin.last t)) = v := by simp [appendPair]
        have hw_at : appendPair σ v w (Fin.last (t + 1)) = w := by simp [appendPair]
        rw [hv_at, hw_at] at hpair_eq
        rw [← hpair_eq]
        have hsnd : ν.map Prod.snd =
            (localDistTuple y (appendPair σ v w) ht2).map
              (fun β ↦ (β (Fin.castSucc (Fin.last t)), β (Fin.last (t + 1)))) := by
          dsimp [ν]; rw [PMF.map_comp]; rfl
        rw [← hsnd]
        have hpt : ∀ α : Fin t → Bool,
            ((ν.map Prod.fst) α).toReal * (conditionalSnd ν α (true, true)).toReal =
            (ν (α, (true, true))).toReal := fun α ↦ by
          rw [← ENNReal.toReal_mul, marginal_mul_conditionalSnd]
        simp_rw [hpt, ← ENNReal.toReal_sum (fun α _ ↦ (PMF.apply_lt_top _ _).ne)]
        congr 1
        rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [Finset.sum_eq_single (true, true)]
        · simp
        · intro p _ hne; simp [Ne.symm hne]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      have hdiff_le : |pmfExpect (seededRounding y Φp Ku U σ ht1)
            (fun C ↦ if v ∈ C ∧ w ∈ C then (1 : ℝ) else 0) - y.val {v, w}| ≤
          ∑ α : Fin t → Bool, ((ν.map Prod.fst) α).toReal *
            |(conditionalSnd ν α (true, true)).toReal -
              ((conditionalSnd ν α).map Prod.fst true).toReal *
              ((conditionalSnd ν α).map Prod.snd true).toReal| := by
        rw [hprob_alg, hprob_y, ← Finset.sum_sub_distrib]
        calc |∑ α : Fin t → Bool, (((ν.map Prod.fst) α).toReal *
                (((conditionalSnd ν α).map Prod.fst true).toReal *
                 ((conditionalSnd ν α).map Prod.snd true).toReal) -
                ((ν.map Prod.fst) α).toReal * (conditionalSnd ν α (true, true)).toReal)|
            ≤ ∑ α : Fin t → Bool, |((ν.map Prod.fst) α).toReal *
                (((conditionalSnd ν α).map Prod.fst true).toReal *
                 ((conditionalSnd ν α).map Prod.snd true).toReal) -
                ((ν.map Prod.fst) α).toReal * (conditionalSnd ν α (true, true)).toReal| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = _ := by
              refine Finset.sum_congr rfl fun α _ ↦ ?_
              rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, abs_sub_comm]
      have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
        (s := (Finset.univ : Finset (Fin t → Bool)))
        (r := fun α ↦ ((ν.map Prod.fst) α).toReal *
          |(conditionalSnd ν α (true, true)).toReal -
            ((conditionalSnd ν α).map Prod.fst true).toReal *
            ((conditionalSnd ν α).map Prod.snd true).toReal|)
        (f := fun α ↦ ((ν.map Prod.fst) α).toReal)
        (g := fun α ↦ ((ν.map Prod.fst) α).toReal *
          ((conditionalSnd ν α (true, true)).toReal -
            ((conditionalSnd ν α).map Prod.fst true).toReal *
            ((conditionalSnd ν α).map Prod.snd true).toReal) ^ 2)
        (fun _ _ ↦ ENNReal.toReal_nonneg)
        (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
        (fun _ _ ↦ by rw [mul_pow, sq_abs]; ring_nf; rfl)
      simp only [Cslib.Probability.PMF.sum_toReal, one_mul] at hcs
      have hsq_le : |pmfExpect (seededRounding y Φp Ku U σ ht1)
            (fun C ↦ if v ∈ C ∧ w ∈ C then (1 : ℝ) else 0) - y.val {v, w}| ^ 2 ≤
          ∑ α : Fin t → Bool, ((ν.map Prod.fst) α).toReal *
            ((conditionalSnd ν α (true, true)).toReal -
              ((conditionalSnd ν α).map Prod.fst true).toReal *
              ((conditionalSnd ν α).map Prod.snd true).toReal) ^ 2 :=
        (pow_le_pow_left₀ (abs_nonneg _) hdiff_le 2).trans hcs
      have hpinsk_sum : (∑ α : Fin t → Bool, ((ν.map Prod.fst) α).toReal *
            ((conditionalSnd ν α (true, true)).toReal -
              ((conditionalSnd ν α).map Prod.fst true).toReal *
              ((conditionalSnd ν α).map Prod.snd true).toReal) ^ 2) ≤
          (Real.log 2 / 2) * condMutualInfo ν := by
        rw [condMutualInfo_eq_sum_mutualInfo ν, Finset.mul_sum]
        refine Finset.sum_le_sum fun α _ ↦ ?_
        have h2 := two_mul_cov_sq_le_log_two_mul_mutualInfo (conditionalSnd ν α)
        have hnn : 0 ≤ ((ν.map Prod.fst) α).toReal := ENNReal.toReal_nonneg
        nlinarith
      exact hsq_le.trans hpinsk_sum
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.2 hU_ne.card_pos
  have hU2_pos : (0 : ℝ) < (U.card : ℝ) ^ 2 := sq_pos_of_pos hU_pos
  refine Real.le_sqrt_of_sq_le ?_
  let E : V × V → ℝ := fun p ↦
    |pmfExpect (seededRounding y Φp Ku U σ ht1)
      (fun C ↦ if p.1 ∈ C ∧ p.2 ∈ C then (1 : ℝ) else 0) - y.val {p.1, p.2}|
  have hcs_pairs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (s := U ×ˢ U)
    (r := fun p ↦ E p) (f := fun _ ↦ (1 : ℝ)) (g := fun p ↦ E p ^ 2)
    (fun _ _ ↦ zero_le_one) (fun _ _ ↦ sq_nonneg _) (fun _ _ ↦ by ring_nf; rfl)
  have hcard_prod : (∑ _p ∈ U ×ˢ U, (1 : ℝ)) = (U.card : ℝ) ^ 2 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_product, Nat.cast_mul, sq]
  rw [hcard_prod] at hcs_pairs
  have hsum_err : ∑ v ∈ U, ∑ w ∈ U, E (v, w) = ∑ p ∈ U ×ˢ U, E p :=
    (Finset.sum_product U U E).symm
  have hsum_sq : ∑ p ∈ U ×ˢ U, E p ^ 2 ≤ (Real.log 2 / 2) *
      ∑ v ∈ U, ∑ w ∈ U,
        condMutualInfo ((localDistTuple y (appendPair σ v w) ht2).map
          fun β ↦ (Fin.init (Fin.init β),
            β (Fin.castSucc (Fin.last t)), β (Fin.last (t + 1)))) := by
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun w hw ↦ hpair_sq v hv w hw
  have hfinal_mul : ((1 / (U.card : ℝ) ^ 2) * ∑ v ∈ U, ∑ w ∈ U, E (v, w)) ^ 2 ≤
      (1 / (U.card : ℝ) ^ 2) * ∑ p ∈ U ×ˢ U, E p ^ 2 := by
    rw [hsum_err, mul_pow, one_div_pow, one_div, one_div]
    calc (((U.card : ℝ) ^ 2) ^ 2)⁻¹ * (∑ p ∈ U ×ˢ U, E p) ^ 2
        = ((U.card : ℝ) ^ 2)⁻¹ * (((U.card : ℝ) ^ 2)⁻¹ * (∑ p ∈ U ×ˢ U, E p) ^ 2) := by
          rw [sq, mul_inv, mul_assoc]
      _ ≤ ((U.card : ℝ) ^ 2)⁻¹ * ∑ p ∈ U ×ˢ U, E p ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hU2_pos.le)
          rw [inv_mul_le_iff₀ hU2_pos]
          exact hcs_pairs
  have hmon : (1 / (U.card : ℝ) ^ 2) * ∑ p ∈ U ×ˢ U, E p ^ 2 ≤
      (Real.log 2 / 2) * ((1 / (U.card : ℝ) ^ 2) *
        ∑ v ∈ U, ∑ w ∈ U,
          condMutualInfo ((localDistTuple y (appendPair σ v w) ht2).map
            fun β ↦ (Fin.init (Fin.init β),
              β (Fin.castSucc (Fin.last t)), β (Fin.last (t + 1))))) := by
    have := mul_le_mul_of_nonneg_left hsum_sq (div_nonneg zero_le_one hU2_pos.le)
    linarith
  exact hfinal_mul.trans hmon

/-- Bijection splitting a `k`-tuple `τ : Fin k → α` at position `t : Fin k` into its prefix of
length `t`, its `t`-th entry, and its suffix of length `k - 1 - t`. -/
private def splitTupleEquiv {α : Type*} {k : ℕ} (t : Fin k) :
    (Fin k → α) ≃ (Fin t.1 → α) × α × (Fin (k - 1 - t.1) → α) where
  toFun τ :=
    ((fun i ↦ τ ⟨i.1, lt_trans i.2 t.2⟩), τ t,
      fun j ↦ τ ⟨t.1 + 1 + j.1, by omega⟩)
  invFun p i :=
    if h1 : i.1 < t.1 then p.1 ⟨i.1, h1⟩
    else if h2 : i.1 = t.1 then p.2.1
    else p.2.2 ⟨i.1 - (t.1 + 1), by omega⟩
  left_inv τ := by
    funext i
    dsimp only
    by_cases h1 : i.1 < t.1
    · simp [h1]
    · by_cases h2 : i.1 = t.1
      · simp only [h1, ↓reduceDIte]
        simp only [h2, ↓reduceDIte]
        exact congrArg τ (Fin.ext h2.symm)
      · simp only [h1, ↓reduceDIte]
        simp only [h2, ↓reduceDIte]
        refine congrArg τ (Fin.ext ?_)
        dsimp only
        omega
  right_inv p := by
    rcases p with ⟨p1, x, p2⟩
    refine Prod.ext (funext fun i ↦ ?_) (Prod.ext ?_ (funext fun j ↦ ?_))
    · simp [i.2]
    · simp
    · dsimp only
      have h1 : ¬ (t.1 + 1 + j.1 < t.1) := by omega
      have h2 : ¬ (t.1 + 1 + j.1 = t.1) := by omega
      simp only [h1, h2, ↓reduceDIte]
      refine congrArg p2 (Fin.ext ?_)
      dsimp only
      omega

/-- **Raghavendra–Tan (2012) / Chromatic Extension of Lemma 16 of Cao et al. 2024**
(`main.tex:885-893`): given a degree-`d` atom-constant `LocalPseudoDist V d` with `k ≥ 1`,
`k + 1 ≤ d`, atom `Ku ∈ Φp.clusters`, and a union of atoms `U` disjoint from `Ku` (with
`y.val {v} = 1` on `Ku` and `0` outside `Ku ∪ U`), there exists a seed tuple `σ : Fin t → V`
(`t < k`, searching at most `k * |U|^k` tuples) such that `μ := seededRounding y Φp Ku U σ _`
satisfies:
1. every `C ∈ μ.support` is a union of atoms of `Φp` with `Ku ⊆ C ⊆ Ku ∪ U`,
2. `Pr[v ∈ C] = y.val {v}` for every `v ∈ V`,
3. `(1 / |U|²) ∑_{v ∈ U} ∑_{w ∈ U} |Pr[v, w ∈ C] - y.val {v, w}| ≤ √(Real.log 2 / (2 * k))`. -/
theorem raghavendraTan_exists {d k : ℕ} (y : LocalPseudoDist V d)
    (Φp : ChromaticClustering V L) (hy_atom : y.AtomConstant Φp)
    (hk1 : 1 ≤ k) (hkd : k + 1 ≤ d)
    {Ku U : Finset V} (hKu : Ku ∈ Φp.clusters)
    (hKu_disj : Disjoint Ku U) (hU_union : ∀ w ∈ U, Φp.clusterOf w ⊆ U)
    (hKu_one : ∀ v ∈ Ku, y.val {v} = 1) (hout_zero : ∀ v ∉ Ku ∪ U, y.val {v} = 0) :
    ∃ μ : PMF (Finset V),
      (∀ C ∈ μ.support, (∀ K ∈ Φp.clusters, (K ∩ C).Nonempty → K ⊆ C) ∧ Ku ⊆ C ∧ C ⊆ Ku ∪ U) ∧
      (∀ v : V, pmfExpect μ (fun C ↦ if v ∈ C then (1 : ℝ) else 0) = y.val {v}) ∧
      (∑ v ∈ U, ∑ w ∈ U,
        |pmfExpect μ (fun C ↦ if v ∈ C ∧ w ∈ C then (1 : ℝ) else 0) - y.val {v, w}| ≤
        Real.sqrt (Real.log 2 / (2 * (k : ℝ))) * (U.card : ℝ) ^ 2) := by
  by_cases hU : U.Nonempty
  · have hU_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.2 hU.card_pos
    let I : Fin k → ℝ := fun t ↦
      ((1 : ℝ) / ((U.card : ℝ) ^ (t.1 + 2))) *
        ∑ σ : Fin t.1 → U, ∑ v ∈ U, ∑ w ∈ U,
          condMutualInfo ((localDistTuple y (appendPair (fun i ↦ (σ i).1) v w) (by omega)).map
            fun β ↦ (Fin.init (Fin.init β),
              β (Fin.castSucc (Fin.last t.1)), β (Fin.last (t.1 + 1))))
    have hI_eq : ∀ t : Fin k, I t =
        ((1 : ℝ) / ((U.card : ℝ) ^ (k + 1))) *
          ∑ τ : Fin k → U, ∑ w ∈ U,
            condMutualInfo (((localDistTuple y (appendVertex (fun i ↦ (τ i).1) w) hkd).map
              fun β ↦ (Fin.init β, β (Fin.last k))).map fun ω ↦
                ((fun i : Fin t.1 ↦ ω.1 ⟨i.1, lt_trans i.2 t.2⟩), ω.1 t, ω.2)) := by
      intro t
      have hterm_eq : ∀ (τ : Fin k → U) (w : V),
          ((localDistTuple y (appendVertex (fun i ↦ (τ i).1) w) hkd).map
            fun β ↦ (Fin.init β, β (Fin.last k))).map
            (fun ω ↦ ((fun i : Fin t.1 ↦ ω.1 ⟨i.1, lt_trans i.2 t.2⟩), ω.1 t, ω.2)) =
          (localDistTuple y (appendPair (fun i : Fin t.1 ↦ (τ ⟨i.1, lt_trans i.2 t.2⟩).1)
            (τ t).1 w) (by omega)).map
            (fun β ↦ (Fin.init (Fin.init β),
              β (Fin.castSucc (Fin.last t.1)), β (Fin.last (t.1 + 1)))) := by
        intro τ w
        let g : Fin (t.1 + 2) → Fin (k + 1) :=
          Fin.snoc (Fin.snoc (fun i : Fin t.1 ↦ Fin.castSucc ⟨i.1, lt_trans i.2 t.2⟩)
            (Fin.castSucc t)) (Fin.last k)
        have h1 : (localDistTuple y (appendVertex (fun i ↦ (τ i).1) w) hkd).map
            (fun β i ↦ β (g i)) =
            localDistTuple y (appendPair (fun i : Fin t.1 ↦ (τ ⟨i.1, lt_trans i.2 t.2⟩).1)
              (τ t).1 w) (by omega) := by
          rw [localDistTuple_map y _ hkd g (by omega)]
          have hfn : appendVertex (fun i ↦ (τ i).1) w ∘ g =
              appendPair (fun i : Fin t.1 ↦ (τ ⟨i.1, lt_trans i.2 t.2⟩).1) (τ t).1 w := by
            funext i
            refine Fin.lastCases ?_ (fun j ↦ ?_) i
            · simp [appendVertex, appendPair, g]
            · refine Fin.lastCases ?_ (fun l ↦ ?_) j
              · simp [appendVertex, appendPair, g]
              · simp only [Function.comp_apply, appendVertex, appendPair, g,
                  Fin.snoc_castSucc]
          rw [hfn]
        rw [← h1, PMF.map_comp, PMF.map_comp]
        congr 1; funext β
        refine Prod.ext (funext fun i ↦ ?_) (Prod.ext ?_ ?_)
        · simp only [Function.comp_apply, Fin.init, g, Fin.snoc_castSucc]
        · simp only [Function.comp_apply, Fin.init, g, Fin.snoc_castSucc, Fin.snoc_last]
        · simp only [Function.comp_apply, g, Fin.snoc_last]
      simp_rw [hterm_eq]
      have hreindex : (∑ τ : Fin k → U, ∑ w ∈ U,
          condMutualInfo ((localDistTuple y (appendPair
            (fun i : Fin t.1 ↦ (τ ⟨i.1, lt_trans i.2 t.2⟩).1) (τ t).1 w) (by omega)).map
            fun β ↦ (Fin.init (Fin.init β),
              β (Fin.castSucc (Fin.last t.1)), β (Fin.last (t.1 + 1))))) =
          ((U.card : ℝ) ^ (k - 1 - t.1)) *
            ∑ σ : Fin t.1 → U, ∑ v ∈ U, ∑ w ∈ U,
              condMutualInfo ((localDistTuple y (appendPair (fun i ↦ (σ i).1) v w)
                (by omega)).map fun β ↦ (Fin.init (Fin.init β),
                  β (Fin.castSucc (Fin.last t.1)), β (Fin.last (t.1 + 1)))) := by
        let F : (Fin t.1 → U) × U × (Fin (k - 1 - t.1) → U) → ℝ := fun p ↦
          ∑ w ∈ U, condMutualInfo ((localDistTuple y (appendPair (fun i ↦ (p.1 i).1) p.2.1.1 w)
            (by omega)).map fun β ↦ (Fin.init (Fin.init β),
              β (Fin.castSucc (Fin.last t.1)), β (Fin.last (t.1 + 1))))
        have hstep : (∑ τ : Fin k → U, ∑ w ∈ U,
            condMutualInfo ((localDistTuple y (appendPair
              (fun i : Fin t.1 ↦ (τ ⟨i.1, lt_trans i.2 t.2⟩).1) (τ t).1 w) (by omega)).map
              fun β ↦ (Fin.init (Fin.init β),
                β (Fin.castSucc (Fin.last t.1)), β (Fin.last (t.1 + 1))))) =
            ∑ p : (Fin t.1 → U) × U × (Fin (k - 1 - t.1) → U), F p :=
          Fintype.sum_equiv (splitTupleEquiv t) _ F (fun _ ↦ rfl)
        rw [hstep, Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [Fintype.sum_prod_type]
        have hconst_tail : ∀ v : U,
            (∑ _s : Fin (k - 1 - t.1) → U, ∑ w ∈ U,
              condMutualInfo ((localDistTuple y (appendPair (fun i ↦ (σ i).1) v.1 w)
                (by omega)).map fun β ↦ (Fin.init (Fin.init β),
                  β (Fin.castSucc (Fin.last t.1)), β (Fin.last (t.1 + 1))))) =
            ((U.card : ℝ) ^ (k - 1 - t.1)) * ∑ w ∈ U,
              condMutualInfo ((localDistTuple y (appendPair (fun i ↦ (σ i).1) v.1 w)
                (by omega)).map fun β ↦ (Fin.init (Fin.init β),
                  β (Fin.castSucc (Fin.last t.1)), β (Fin.last (t.1 + 1)))) := by
          intro v
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun,
            Fintype.card_coe, Fintype.card_fin, Nat.cast_pow]
        dsimp only [F]
        simp_rw [hconst_tail, ← Finset.mul_sum]
        congr 1
        exact Finset.sum_coe_sort U (fun v ↦ ∑ w ∈ U,
          condMutualInfo ((localDistTuple y (appendPair (fun i ↦ (σ i).1) v w)
            (by omega)).map fun β ↦ (Fin.init (Fin.init β),
              β (Fin.castSucc (Fin.last t.1)), β (Fin.last (t.1 + 1)))))
      rw [hreindex]
      dsimp only [I]
      have hexp : (t.1 + 2) + (k - 1 - t.1) = k + 1 := by omega
      have hpow : (U.card : ℝ) ^ (k + 1) =
          (U.card : ℝ) ^ (t.1 + 2) * (U.card : ℝ) ^ (k - 1 - t.1) := by
        rw [← pow_add, hexp]
      rw [hpow]
      have hp1 : ((U.card : ℝ) ^ (t.1 + 2)) ≠ 0 := pow_ne_zero _ hU_pos.ne'
      have hp2 : ((U.card : ℝ) ^ (k - 1 - t.1)) ≠ 0 := pow_ne_zero _ hU_pos.ne'
      field_simp [hp1, hp2]
    have hsum_I_le : ∑ t : Fin k, I t ≤ 1 := by
      simp_rw [hI_eq]
      rw [← Finset.mul_sum, Finset.sum_comm]
      calc ((1 : ℝ) / (U.card : ℝ) ^ (k + 1)) *
            ∑ τ : Fin k → U, ∑ t : Fin k, ∑ w ∈ U,
              condMutualInfo (((localDistTuple y (appendVertex (fun i ↦ (τ i).1) w) hkd).map
                fun β ↦ (Fin.init β, β (Fin.last k))).map fun ω ↦
                  ((fun i : Fin t.1 ↦ ω.1 ⟨i.1, lt_trans i.2 t.2⟩), ω.1 t, ω.2))
          = ((1 : ℝ) / (U.card : ℝ) ^ (k + 1)) *
            ∑ τ : Fin k → U, ∑ w ∈ U, ∑ t : Fin k,
              condMutualInfo (((localDistTuple y (appendVertex (fun i ↦ (τ i).1) w) hkd).map
                fun β ↦ (Fin.init β, β (Fin.last k))).map fun ω ↦
                  ((fun i : Fin t.1 ↦ ω.1 ⟨i.1, lt_trans i.2 t.2⟩), ω.1 t, ω.2)) := by
            congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ ≤ ((1 : ℝ) / (U.card : ℝ) ^ (k + 1)) * ∑ _τ : Fin k → U, ∑ _w ∈ U, (1 : ℝ) := by
            refine mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun τ _ ↦ Finset.sum_le_sum fun w _ ↦
                sum_condMutualInfo_prefix_le_one _) (by positivity)
        _ = 1 := by
            simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fun,
              Fintype.card_coe, Fintype.card_fin, Nat.cast_pow]
            rw [← pow_succ]
            have hne : ((U.card : ℝ) ^ (k + 1)) ≠ 0 := pow_ne_zero _ hU_pos.ne'
            field_simp [hne]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
    have hex_t : ∃ t : Fin k, I t ≤ 1 / (k : ℝ) := by
      by_contra hall; push Not at hall
      have hgt : (1 : ℝ) < ∑ t : Fin k, I t := by
        calc (1 : ℝ) = ∑ _t : Fin k, (1 / (k : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
              field_simp [hk_pos.ne']
          _ < ∑ t : Fin k, I t :=
              Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.2 ⟨⟨0, by omega⟩⟩)
                fun t _ ↦ hall t
      linarith
    rcases hex_t with ⟨t, ht_le⟩
    have hex_σ : ∃ σ : Fin t.1 → U,
        ((1 : ℝ) / ((U.card : ℝ) ^ 2)) *
          ∑ v ∈ U, ∑ w ∈ U,
            condMutualInfo ((localDistTuple y (appendPair (fun i ↦ (σ i).1) v w) (by omega)).map
              fun β ↦ (Fin.init (Fin.init β),
                β (Fin.castSucc (Fin.last t.1)), β (Fin.last (t.1 + 1)))) ≤ 1 / (k : ℝ) := by
      by_contra hall; push Not at hall
      have hUt_pos : (0 : ℝ) < (U.card : ℝ) ^ t.1 := pow_pos hU_pos t.1
      have hne_fun : (Finset.univ : Finset (Fin t.1 → U)).Nonempty :=
        Finset.univ_nonempty_iff.2 ⟨fun _ ↦ ⟨hU.choose, hU.choose_spec⟩⟩
      have hgt : 1 / (k : ℝ) < I t := by
        dsimp only [I]
        have hpow : (U.card : ℝ) ^ (t.1 + 2) = (U.card : ℝ) ^ t.1 * (U.card : ℝ) ^ 2 :=
          pow_add _ _ _
        have hsum_gt : (U.card : ℝ) ^ t.1 * (1 / (k : ℝ)) <
            ∑ σ : Fin t.1 → U, ((1 : ℝ) / ((U.card : ℝ) ^ 2)) *
              ∑ v ∈ U, ∑ w ∈ U,
                condMutualInfo ((localDistTuple y (appendPair (fun i ↦ (σ i).1) v w)
                  (by omega)).map fun β ↦ (Fin.init (Fin.init β),
                    β (Fin.castSucc (Fin.last t.1)), β (Fin.last (t.1 + 1)))) := by
          calc (U.card : ℝ) ^ t.1 * (1 / (k : ℝ))
              = ∑ _σ : Fin t.1 → U, (1 / (k : ℝ)) := by
                rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun,
                  Fintype.card_coe, Fintype.card_fin, Nat.cast_pow]
            _ < _ := Finset.sum_lt_sum_of_nonempty hne_fun fun σ _ ↦ hall σ
        rw [← Finset.mul_sum] at hsum_gt
        have hrew : ((1 : ℝ) / ((U.card : ℝ) ^ (t.1 + 2))) =
            ((1 : ℝ) / ((U.card : ℝ) ^ t.1)) * ((1 : ℝ) / ((U.card : ℝ) ^ 2)) := by
          rw [hpow]; ring
        rw [hrew, mul_assoc]
        have := mul_lt_mul_of_pos_left hsum_gt (one_div_pos.2 hUt_pos)
        rwa [← mul_assoc, one_div_mul_cancel hUt_pos.ne', one_mul] at this
      linarith
    rcases hex_σ with ⟨σ, hσ_le⟩
    have ht2 : t.1 + 2 ≤ d := by omega
    have ht1 : t.1 + 1 ≤ d := Nat.le_of_succ_le ht2
    refine ⟨seededRounding y Φp Ku U (fun i ↦ (σ i).1) ht1,
      fun C hC ↦ mem_support_seededRounding y Φp hKu _ ht1 hC,
      fun v ↦ seededRounding_prob_mem y Φp hy_atom hKu hKu_disj hU_union hKu_one hout_zero _ ht1 v,
      ?_⟩
    have herr := seededRounding_avg_pair_err_le y Φp hy_atom hKu hKu_disj hU_union hU hKu_one
      hout_zero (fun i ↦ (σ i).1) ht2
    have hsqrt_le : Real.sqrt ((Real.log 2 / 2) *
        (((1 : ℝ) / ((U.card : ℝ) ^ 2)) *
          ∑ v ∈ U, ∑ w ∈ U,
            condMutualInfo ((localDistTuple y (appendPair (fun i ↦ (σ i).1) v w) ht2).map
              fun β ↦ (Fin.init (Fin.init β),
                β (Fin.castSucc (Fin.last t.1)), β (Fin.last (t.1 + 1)))))) ≤
        Real.sqrt (Real.log 2 / (2 * (k : ℝ))) := by
      refine Real.sqrt_le_sqrt ?_
      have h1 : (Real.log 2 / 2) * (1 / (k : ℝ)) = Real.log 2 / (2 * (k : ℝ)) := by ring
      rw [← h1]
      exact mul_le_mul_of_nonneg_left hσ_le
        (div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num))
    have hU2_pos : (0 : ℝ) < (U.card : ℝ) ^ 2 := sq_pos_of_pos hU_pos
    have hcomb := herr.trans hsqrt_le
    rw [one_div_mul_eq_div, div_le_iff₀ hU2_pos] at hcomb
    exact hcomb
  · rw [Finset.not_nonempty_iff_eq_empty] at hU
    subst hU
    have h1d : 0 + 1 ≤ d := by omega
    refine ⟨seededRounding y Φp Ku ∅ Fin.elim0 h1d,
      fun C hC ↦ mem_support_seededRounding y Φp hKu _ h1d hC,
      fun v ↦ seededRounding_prob_mem y Φp hy_atom hKu hKu_disj hU_union hKu_one hout_zero _ h1d v,
      by simp⟩

end SeededRounding

end Papers.arxiv_2507_15417
