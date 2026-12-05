module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Z. Sobel, "Congested Clique Counting
   for Local Gibbs Distributions", arXiv:2508.13083, https://arxiv.org/abs/2508.13083. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13083.GibbsDefs
public import Papers.arxiv_2508_13083.CongestedClique
public import Papers.arxiv_2508_13083.DistributedMH
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fast `O(n^{1/3})`-Round Simulation of Distributed Metropolis-Hastings (Theorem 1)

This module formalizes **Theorem 1 (`simulationTheorem`, lines 80 & 233)** of Joshua Z. Sobel,
*Congested Clique Counting for Local Gibbs Distributions*, `arXiv:2508.13083`: an explicit,
deterministic-schedule randomized Congested Clique protocol simulating one transition of `n`
parallel instances of the Distributed Metropolis-Hastings Markov chain (possibly at distinct
inverse temperatures) in `40 + 320 * ⌊n^{1/3}⌋ ≤ 40 + 320 * n^{1/3}` synchronous point-to-point
rounds with message alphabet `Option EInfo ⊕ (𝒜 × Option 𝒜) ⊕ Bool` (`O(log n)` bits whenever
`|EInfo|, |𝒜| ≤ poly(n)`), producing the exact product transition distribution.

## Main definitions

* `Papers.arxiv_2508_13083.twoHopAggregateT`: transposed `O(n^{1/3})`-round two-hop subcube
  aggregation collecting values from `subcubeMachine x (blockOf u) (blockOf ch)` over all `x`.
* `Papers.arxiv_2508_13083.LocalMRFSpec`, `Papers.arxiv_2508_13083.ValidEdgeInfo`: local
  pairwise MRF family for `n` chains on `Fin n` with finite edge annotations `EInfo` and vertex
  annotations `VInfo`.
* `Papers.arxiv_2508_13083.SimMsg`, `Papers.arxiv_2508_13083.SimInput`,
  `Papers.arxiv_2508_13083.simulateNChainsStep`: explicit `O(n^{1/3})`-round `RandCCProtocol`
  simulating one step of `n` parallel Distributed Metropolis-Hastings chains.

## Main results

* `Papers.arxiv_2508_13083.simulateNChainsStep_rounds_le`,
  `Papers.arxiv_2508_13083.simulateNChainsStep_runPMF`,
  `Papers.arxiv_2508_13083.simulateNChainsSteps_runPMF`,
  `Papers.arxiv_2508_13083.simulationTheorem`: Theorem 1 (Section 1.1 & Section 3.2).
-/

public section

open scoped NNReal ENNReal
open Cslib.Probability.PMF

universe u

namespace Papers.arxiv_2508_13083

/-! ### Abstract Product-PMF Projection Lemmas -/

private theorem pmf_map_apply_inj {α β : Type*} (p : PMF α) {f : α → β}
    (hf : Function.Injective f) (a : α) : (p.map f) (f a) = p a := by
  rw [PMF.map_apply, tsum_eq_single a]
  · simp
  · intro b hb; rw [ite_eq_right (fun h ↦ hb (hf h).symm)]

private theorem pi_map_sigma_clean {I : Type*} [Fintype I] {J : I → Type*} [∀ i, Fintype (J i)]
    {β : Type*} [Finite β] (p : (i : I) → J i → PMF β) :
    (pi fun i ↦ pi (p i)).map (fun g (k : Σ i, J i) ↦ g k.1 k.2) =
      pi (fun k : Σ i, J i ↦ p k.1 k.2) := by
  let F : ((i : I) → J i → β) → (Σ i, J i) → β := fun g k ↦ g k.1 k.2
  have hinj : Function.Injective F := fun g₁ g₂ heq ↦ by
    funext i j; exact congrFun heq ⟨i, j⟩
  ext h
  have hpre : F (fun i j ↦ h ⟨i, j⟩) = h := funext fun ⟨_, _⟩ ↦ rfl
  have hmap := pmf_map_apply_inj (pi fun i ↦ pi (p i)) hinj (fun i j ↦ h ⟨i, j⟩)
  rw [hpre] at hmap
  change ((pi fun i ↦ pi (p i)).map F) h = (pi fun k : Σ i, J i ↦ p k.1 k.2) h
  rw [hmap, pi_apply, pi_apply]
  simp_rw [pi_apply]
  exact (Fintype.prod_sigma (fun k : Σ i, J i ↦ p k.1 k.2 (h k))).symm

private theorem pi_map_comp_inj {I J β : Type*} [Fintype I] [Fintype J] [Finite β]
    (p : J → PMF β) (f : I → J) (hf : Function.Injective f) :
    (pi p).map (fun g i ↦ g (f i)) = pi (fun i ↦ p (f i)) := by
  classical
  let _ := Fintype.ofFinite β
  let S : Finset J := Finset.univ.image f
  let e : (J → β) ≃ (I → β) × ({j : J // j ∉ S} → β) :=
    { toFun := fun g ↦ (fun i ↦ g (f i), fun j ↦ g j.1)
      invFun := fun pair j ↦
        if hj : j ∈ S then pair.1 (Finset.mem_image.mp hj).choose
        else pair.2 ⟨j, hj⟩
      left_inv := fun g ↦ by
        funext j
        by_cases hj : j ∈ S
        · simp only [dite_eq_left hj]
          exact congrArg g (Finset.mem_image.mp hj).choose_spec.2
        · simp only [dite_eq_right hj]
      right_inv := fun ⟨h₁, h₂⟩ ↦ by
        refine Prod.ext (funext fun i ↦ ?_) (funext fun ⟨j, hj⟩ ↦ ?_)
        · have hi : f i ∈ S := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
          simp only [dite_eq_left hi]
          exact congrArg h₁ (hf (Finset.mem_image.mp hi).choose_spec.2)
        · simp only [dite_eq_right hj] }
  ext h
  rw [PMF.map_apply, tsum_fintype, pi_apply]
  refine (Finset.sum_congr rfl fun _ _ ↦ by congr 1).trans ((Fintype.sum_equiv e
    (fun b : J → β ↦ if h = (fun i ↦ b (f i)) then (pi p) b else 0)
    (fun pair : (I → β) × ({j : J // j ∉ S} → β) ↦ if h = pair.1 then (pi p) (e.symm pair) else 0)
    (fun g ↦ by rw [e.symm_apply_apply]; rfl)).trans ?_)
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single h]
  · simp only [ite_true]
    have hfac : ∀ r : {j : J // j ∉ S} → β,
        (pi p) (e.symm (h, r)) =
          (∏ i : I, p (f i) (h i)) * ∏ j : {j : J // j ∉ S}, p j.1 (r j) := by
      intro r
      rw [pi_apply, ← Finset.prod_mul_prod_compl S (fun j ↦ p j (e.symm (h, r) j))]
      congr 1
      · rw [Finset.prod_image (fun a _ b _ hab ↦ hf hab)]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hi : f i ∈ S := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
        have hval : e.symm (h, r) (f i) = h i := by
          change (if hj : f i ∈ S then h (Finset.mem_image.mp hj).choose else r ⟨f i, hj⟩) = h i
          rw [dite_eq_left hi]
          exact congrArg h (hf (Finset.mem_image.mp hi).choose_spec.2)
        rw [hval]
      · rw [Finset.prod_subtype Sᶜ (fun _ ↦ Finset.mem_compl)
            (fun j ↦ p j (e.symm (h, r) j))]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hj : j.1 ∉ S := j.2
        have hval : e.symm (h, r) j.1 = r j := by
          change (if hj' : j.1 ∈ S then h (Finset.mem_image.mp hj').choose else r ⟨j.1, hj'⟩) = r j
          rw [dite_eq_right hj]
        rw [hval]
    simp_rw [hfac, ← Finset.mul_sum]
    have hsum1 : ∑ r : {j : J // j ∉ S} → β, ∏ j : {j : J // j ∉ S}, p j.1 (r j) = 1 := by
      rw [← Fintype.prod_sum]
      refine Finset.prod_eq_one fun j _ ↦ ?_
      exact (tsum_fintype _).symm.trans (p j.1).tsum_coe
    rw [hsum1, mul_one]
  · intro h' _ hne
    refine Finset.sum_eq_zero fun _ _ ↦ ?_
    simp [hne.symm]
  · intro hn; exact absurd (Finset.mem_univ h) hn

private theorem pi_map_transpose {I K β : Type*} [Fintype I] [Fintype K] [Finite β]
    (p : I → K → PMF β) :
    (pi fun i ↦ pi (p i)).map (fun f k i ↦ f i k) = pi (fun k ↦ pi fun i ↦ p i k) := by
  let F : (I → K → β) → K → I → β := fun f k i ↦ f i k
  have hinj : Function.Injective F := fun f₁ f₂ heq ↦ by
    funext i k; exact congrFun (congrFun heq k) i
  ext h
  have hpre : F (fun i k ↦ h k i) = h := rfl
  change ((pi fun i ↦ pi (p i)).map F) h = (pi fun k ↦ pi fun i ↦ p i k) h
  rw [← hpre, Cslib.Probability.PMF.map_apply_of_injective _ hinj, pi_apply, pi_apply]
  simp_rw [pi_apply]
  exact Finset.prod_comm

/-! ### Transposed Two-Hop Subcube Aggregation (`twoHopAggregateT`) -/

section AggregateT

private def hop2IdxT {m : ℕ} (c : Fin m) (t s : Fin 8) : Fin (64 * m) :=
  ⟨(c.1 * 8 + t.1) * 8 + s.1, by omega⟩

private def hop2DecT {m : ℕ} (_hm : 0 < m) (k : Fin (64 * m)) : Fin m × Fin 8 × Fin 8 :=
  (⟨k.1 / 64, (Nat.div_lt_iff_lt_mul (by norm_num)).mpr (by have hk := k.2; omega)⟩,
   ⟨(k.1 / 8) % 8, Nat.mod_lt _ (by norm_num)⟩,
   ⟨k.1 % 8, Nat.mod_lt _ (by norm_num)⟩)

private theorem hop2DecT_hop2IdxT {m : ℕ} (hm : 0 < m) (c : Fin m) (t s : Fin 8) :
    hop2DecT hm (hop2IdxT c t s) = (c, t, s) := by
  unfold hop2DecT hop2IdxT
  refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;> dsimp only <;> omega

/-- Transposed reverse Hop-1 protocol (`64 * m` rounds): each subcube machine `M = (x, y, z)`
sends its table entry `g M u ch` (with `u` in block `y`, `ch` in block `z`) to relay `(i, j, r₃)`,
which folds over all `x : Fin m`. -/
private noncomputable def twoHopAggregateTHop1 {n : ℕ} (hn : 1 ≤ n) {β : Type u}
    (op : β → β → β) [Std.Commutative op] [Std.Associative op] (e : β) :
    CCProtocol.{u, u, u, u} n (fun _ ↦ Fin n → Fin n → β) β (fun _ ↦ Fin 8 → Fin n → β) where
  rounds := 64 * cubeRoot n
  State _ := (Fin n → Fin n → β) × (Fin 8 → Fin n → β)
  init _ g := (g, fun _ _ ↦ e)
  send k mach st relay :=
    let (c, t, s) := hop2DecT (one_le_cubeRoot hn) k
    match machineTriple hn mach, machineTriple hn relay with
    | some (_, y, z), some (i, j, r₃) =>
      let a := finSub r₃ z
      match decodeVertex hn y a c t, decodeVertex hn z i j s with
      | some u, some ch => st.1 u ch
      | _, _ => e
    | _, _ => e
  step k relay st inbox :=
    let (c, t, s) := hop2DecT (one_le_cubeRoot hn) k
    match machineTriple hn relay with
    | none => st
    | some (_, _, r₃) =>
      (st.1, fun s' u ↦
        if s' = s ∧ offC hn u = c ∧ offT hn u = t then
          let y := blockOf hn u
          let z := finSub r₃ (offA hn u)
          Finset.univ.fold op e (fun x : Fin (cubeRoot n) ↦ inbox (subcubeMachine x y z))
        else
          st.2 s' u)
  out _ st := st.2

private noncomputable def twoHopAggregateTHop2 {n : ℕ} (hn : 1 ≤ n) {β : Type u} (e : β) :
    CCProtocol.{u, u, u, u} n (fun _ ↦ Fin 8 → Fin n → β) β (fun _ ↦ Fin n → β) where
  rounds := 8
  State _ := (Fin 8 → Fin n → β) × (Fin n → β)
  init _ agg := (agg, fun _ ↦ e)
  send s _ st u := st.1 s u
  step s u st inbox :=
    (st.1, fun ch ↦
      if offT hn ch = s then
        inbox (subcubeMachine (offA hn ch) (offC hn ch) (finAdd (offA hn u) (blockOf hn ch)))
      else
        st.2 ch)
  out _ st := st.2

/-- Transposed reverse two-hop subcube aggregation protocol (`64 * m + 8` rounds):
each vertex `u` receives `Finset.univ.fold op e (fun x ↦ g (subcubeMachine x (blockOf u)
(blockOf ch)) u ch)` for every chain `ch : Fin n`. -/
noncomputable def twoHopAggregateT {n : ℕ} (hn : 1 ≤ n) {β : Type u}
    (op : β → β → β) [Std.Commutative op] [Std.Associative op] (e : β) :
    CCProtocol.{u, u, u, u} n (fun _ ↦ Fin n → Fin n → β) β (fun _ ↦ Fin n → β) :=
  (twoHopAggregateTHop1 hn op e).seq (twoHopAggregateTHop2 hn e)

theorem twoHopAggregateT_rounds {n : ℕ} (hn : 1 ≤ n) {β : Type u}
    (op : β → β → β) [Std.Commutative op] [Std.Associative op] (e : β) :
    (twoHopAggregateT hn op e).rounds = 64 * cubeRoot n + 8 := by
  rw [twoHopAggregateT, CCProtocol.rounds_seq]
  rfl

theorem twoHopAggregateT_rounds_le {n : ℕ} (hn : 1 ≤ n) {β : Type u}
    (op : β → β → β) [Std.Commutative op] [Std.Associative op] (e : β) :
    ((twoHopAggregateT hn op e).rounds : ℝ) ≤ 64 * (n : ℝ) ^ ((1 : ℝ) / 3) + 8 := by
  rw [twoHopAggregateT_rounds]
  push_cast
  linarith [cubeRoot_le_rpow n]

theorem twoHopAggregateT_correct {n : ℕ} (hn : 1 ≤ n) {β : Type u}
    (op : β → β → β) [Std.Commutative op] [Std.Associative op] (e : β)
    (g : Fin n → Fin n → Fin n → β) (u ch : Fin n) :
    (twoHopAggregateT hn op e).run g u ch =
      Finset.univ.fold op e
        (fun x : Fin (cubeRoot n) ↦ g (subcubeMachine x (blockOf hn u) (blockOf hn ch)) u ch) := by
  rw [twoHopAggregateT, CCProtocol.run_seq]
  set agg := (twoHopAggregateTHop1 hn op e).run g
  set relay := subcubeMachine (offA hn ch) (offC hn ch) (finAdd (offA hn u) (blockOf hn ch))
  have hm : 0 < cubeRoot n := one_le_cubeRoot hn
  have hHop1 : agg relay (offT hn ch) u =
      Finset.univ.fold op e
        (fun x : Fin (cubeRoot n) ↦
          g (subcubeMachine x (blockOf hn u) (blockOf hn ch)) u ch) := by
    set rStar := hop2IdxT (offC hn u) (offT hn u) (offT hn ch)
    have hAt : ∀ (k : ℕ) (hk : k ≤ (twoHopAggregateTHop1 hn op e).rounds),
        (∀ v, ((twoHopAggregateTHop1 hn op e).runAt g k hk v).1 = g v) ∧
        (rStar.1 < k →
          ((twoHopAggregateTHop1 hn op e).runAt g k hk relay).2 (offT hn ch) u =
            Finset.univ.fold op e (fun x : Fin (cubeRoot n) ↦
              g (subcubeMachine x (blockOf hn u) (blockOf hn ch)) u ch)) := by
      intro k hk
      induction k with
      | zero =>
        exact ⟨fun v ↦ by rw [CCProtocol.runAt_zero]; rfl, fun hlt ↦ absurd hlt (Nat.not_lt_zero _)⟩
      | succ k ih =>
        rcases ih (Nat.le_of_succ_le hk) with ⟨hg, hval⟩
        refine ⟨fun v ↦ ?_, fun hlt ↦ ?_⟩
        · rw [CCProtocol.runAt_succ]
          dsimp only [twoHopAggregateTHop1]
          cases machineTriple hn v <;> exact hg v
        · rw [CCProtocol.runAt_succ]
          set prev := (twoHopAggregateTHop1 hn op e).runAt g k (Nat.le_of_succ_le hk)
          have hk' : k < 64 * cubeRoot n := hk
          set dec := hop2DecT hm ⟨k, hk'⟩
          dsimp only [twoHopAggregateTHop1]
          rw [machineTriple_subcubeMachine hn]
          dsimp only
          by_cases heq : k = rStar.1
          · have hfin : (⟨k, hk'⟩ : Fin (64 * cubeRoot n)) = rStar := Fin.ext heq
            have hdec : dec = (offC hn u, offT hn u, offT hn ch) := by
              simp only [dec, hfin, rStar, hop2DecT_hop2IdxT]
            have hcond : offT hn ch = dec.2.2 ∧ offC hn u = dec.1 ∧ offT hn u = dec.2.1 := by
              simp [hdec]
            rw [ite_eq_left hcond]
            congr 1
            funext x
            rw [finSub_finAdd_left, machineTriple_subcubeMachine hn]
            change (match decodeVertex hn (blockOf hn u)
                (finSub (finAdd (offA hn u) (blockOf hn ch)) (blockOf hn ch)) dec.1 dec.2.1,
                decodeVertex hn (blockOf hn ch) (offA hn ch) (offC hn ch) dec.2.2 with
              | some u', some ch' =>
                (prev (subcubeMachine x (blockOf hn u) (blockOf hn ch))).1 u' ch'
              | _, _ => e) = g (subcubeMachine x (blockOf hn u) (blockOf hn ch)) u ch
            simp only [hdec, finSub_finAdd_right, decodeVertex_eq_some hn u,
              decodeVertex_eq_some hn ch, hg]
          · have hnot : ¬(offT hn ch = dec.2.2 ∧ offC hn u = dec.1 ∧ offT hn u = dec.2.1) := by
              rintro ⟨hs, hc, ht⟩
              apply heq
              have hidx : hop2IdxT dec.1 dec.2.1 dec.2.2 = ⟨k, hk'⟩ := by
                unfold dec hop2DecT hop2IdxT
                apply Fin.ext
                dsimp only
                omega
              have hstar : hop2IdxT dec.1 dec.2.1 dec.2.2 = rStar := by
                simp [rStar, hc, ht, hs]
              exact congrArg Fin.val (hidx.symm.trans hstar)
            rw [ite_eq_right hnot]
            exact hval (by omega)
    dsimp only [agg]
    rw [CCProtocol.run_eq]
    exact (hAt (twoHopAggregateTHop1 hn op e).rounds le_rfl).2 rStar.2
  have hHop2 : ∀ (k : ℕ) (hk : k ≤ (twoHopAggregateTHop2 hn e).rounds),
      (∀ v, ((twoHopAggregateTHop2 hn e).runAt agg k hk v).1 = agg v) ∧
      ((offT hn ch).1 < k → ((twoHopAggregateTHop2 hn e).runAt agg k hk u).2 ch =
        agg relay (offT hn ch) u) := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨fun v ↦ by rw [CCProtocol.runAt_zero]; rfl, fun hlt ↦ absurd hlt (Nat.not_lt_zero _)⟩
    | succ k ih =>
      rcases ih (Nat.le_of_succ_le hk) with ⟨ha, hval⟩
      refine ⟨fun v ↦ ?_, fun hlt ↦ ?_⟩
      · rw [CCProtocol.runAt_succ]; exact ha v
      · rw [CCProtocol.runAt_succ]
        set prev := (twoHopAggregateTHop2 hn e).runAt agg k (Nat.le_of_succ_le hk)
        have hk' : k < 8 := hk
        dsimp only [twoHopAggregateTHop2]
        by_cases heq : offT hn ch = ⟨k, hk'⟩
        · rw [ite_eq_left heq, ha relay, heq]
        · rw [ite_eq_right heq]
          have hlt' : (offT hn ch).1 < k := by
            have hne : (offT hn ch).1 ≠ k := fun h ↦ heq (Fin.ext h)
            omega
          exact hval hlt'
  rw [CCProtocol.run_eq]
  exact ((hHop2 (twoHopAggregateTHop2 hn e).rounds le_rfl).2 (offT hn ch).2).trans hHop1

end AggregateT

/-! ### Local Pairwise MRF Families and Theorem 1 (`simulationTheorem`) -/

/-- A distributed local pairwise MRF specification for `n` parallel chains on `Fin n` with finite
edge annotation type `EInfo`, vertex annotation type `VInfo`, and label alphabet `𝒜`. Each chain
`ch : Fin n` may have its own vertex/edge constraints and activation probability `actProb ch`. -/
@[ext]
structure LocalMRFSpec (n : ℕ) (EInfo VInfo 𝒜 : Type) [Fintype 𝒜] where
  /-- Local vertex constraint `b_{ch, v}` depending only on `v`'s incident edge annotations and
  vertex annotation. -/
  vertexWeight : Fin n → Fin n → (Fin n → Option EInfo) → VInfo → 𝒜 → ℝ≥0
  /-- Positivity of total local vertex weight for every chain, vertex, and local input. -/
  vertexWeight_pos : ∀ ch v adj vi, 0 < ∑ a : 𝒜, vertexWeight ch v adj vi a
  /-- Local edge constraint `A_{ch, (u, w)}` depending on the edge annotation `info : EInfo`. -/
  edgeWeight : Fin n → Fin n → Fin n → EInfo → 𝒜 → 𝒜 → ℝ≥0
  /-- Orientation consistency of edge constraints. -/
  edgeWeight_symm : ∀ ch u w info x y,
    edgeWeight ch w u info y x = edgeWeight ch u w info x y
  /-- Per-chain activation probability `p_ch ∈ [0, 1]`. -/
  actProb : Fin n → ℝ≥0
  /-- Activation probabilities lie in `[0, 1]`. -/
  actProb_le_one : ∀ ch, actProb ch ≤ 1

/-- Validity predicate stating that distributed edge annotations `edgeInfo : Fin n → Fin n →
Option EInfo` faithfully represent the undirected simple graph `G`. -/
structure ValidEdgeInfo {n : ℕ} {EInfo : Type} (G : SimpleGraph (Fin n))
    (edgeInfo : Fin n → Fin n → Option EInfo) : Prop where
  /-- Edge annotations are symmetric across undirected edges. -/
  symm : ∀ u w, edgeInfo w u = edgeInfo u w
  /-- An entry `edgeInfo u w` is `some _` if and only if `G.Adj u w`. -/
  isSome_iff : ∀ u w, (edgeInfo u w).isSome ↔ G.Adj u w

namespace LocalMRFSpec

variable {n : ℕ} {EInfo VInfo 𝒜 : Type} [Fintype 𝒜]

/-- Construct the concrete `PairwiseMRF (Fin n) 𝒜 G` for chain `ch` from a `LocalMRFSpec` and
valid distributed annotations `(edgeInfo, vInfo)`. -/
def toPairwiseMRF (spec : LocalMRFSpec n EInfo VInfo 𝒜)
    {G : SimpleGraph (Fin n)} (edgeInfo : Fin n → Fin n → Option EInfo)
    (hE : ValidEdgeInfo G edgeInfo) (vInfo : Fin n → VInfo) (ch : Fin n) :
    PairwiseMRF (Fin n) 𝒜 G where
  vertexWeight v a := spec.vertexWeight ch v (edgeInfo v) (vInfo v) a
  edgeWeight u w x y :=
    match edgeInfo u w with
    | some info => spec.edgeWeight ch u w info x y
    | none => 1
  edgeWeight_symm u w x y := by
    rw [hE.symm u w]
    cases h : edgeInfo u w with
    | none => rfl
    | some info => exact spec.edgeWeight_symm ch u w info x y

theorem toPairwiseMRF_vertexWeight (spec : LocalMRFSpec n EInfo VInfo 𝒜)
    {G : SimpleGraph (Fin n)} (edgeInfo : Fin n → Fin n → Option EInfo)
    (hE : ValidEdgeInfo G edgeInfo) (vInfo : Fin n → VInfo) (ch v : Fin n) (a : 𝒜) :
    (spec.toPairwiseMRF edgeInfo hE vInfo ch).vertexWeight v a =
      spec.vertexWeight ch v (edgeInfo v) (vInfo v) a := by
  rfl

theorem toPairwiseMRF_edgeWeight (spec : LocalMRFSpec n EInfo VInfo 𝒜)
    {G : SimpleGraph (Fin n)} (edgeInfo : Fin n → Fin n → Option EInfo)
    (hE : ValidEdgeInfo G edgeInfo) (vInfo : Fin n → VInfo) (ch u w : Fin n) (x y : 𝒜) :
    (spec.toPairwiseMRF edgeInfo hE vInfo ch).edgeWeight u w x y =
      match edgeInfo u w with
      | some info => spec.edgeWeight ch u w info x y
      | none => 1 := by
  rfl

theorem toPairwiseMRF_vertexWeight_pos (spec : LocalMRFSpec n EInfo VInfo 𝒜)
    {G : SimpleGraph (Fin n)} (edgeInfo : Fin n → Fin n → Option EInfo)
    (hE : ValidEdgeInfo G edgeInfo) (vInfo : Fin n → VInfo) (ch v : Fin n) :
    0 < ∑ a : 𝒜, (spec.toPairwiseMRF edgeInfo hE vInfo ch).vertexWeight v a :=
  spec.vertexWeight_pos ch v (edgeInfo v) (vInfo v)

/-- Local edge-potential maximum computed solely from `(ch, u, w, info)`. -/
noncomputable def localEdgeMax (spec : LocalMRFSpec n EInfo VInfo 𝒜)
    (ch u w : Fin n) (info : EInfo) : ℝ≥0 :=
  Finset.univ.sup fun xy : 𝒜 × 𝒜 ↦ spec.edgeWeight ch u w info xy.1 xy.2

/-- Local normalized edge factor computed solely from `(ch, u, w, info, x, y)`. -/
noncomputable def localEdgeFactor (spec : LocalMRFSpec n EInfo VInfo 𝒜)
    (ch u w : Fin n) (info : EInfo) (x y : 𝒜) : ℝ≥0 :=
  if spec.localEdgeMax ch u w info = 0 then 0
  else spec.edgeWeight ch u w info x y / spec.localEdgeMax ch u w info

/-- Local edge acceptance probability computed solely from `(ch, u, w, info, xu, xw, pu, pw)`. -/
noncomputable def localEdgeAcceptProb (spec : LocalMRFSpec n EInfo VInfo 𝒜)
    (ch u w : Fin n) (info : EInfo) (xu xw : 𝒜) (pu pw : Option 𝒜) : ℝ≥0 :=
  match pu, pw with
  | none, none => 1
  | some su, none => spec.localEdgeFactor ch u w info su xw
  | none, some sw => spec.localEdgeFactor ch u w info xu sw
  | some su, some sw =>
    spec.localEdgeFactor ch u w info xu sw *
      spec.localEdgeFactor ch u w info su xw *
      spec.localEdgeFactor ch u w info su sw

theorem edgeAcceptProb_toPairwiseMRF (spec : LocalMRFSpec n EInfo VInfo 𝒜)
    {G : SimpleGraph (Fin n)} {edgeInfo : Fin n → Fin n → Option EInfo}
    (hE : ValidEdgeInfo G edgeInfo) (vInfo : Fin n → VInfo) (ch u w : Fin n)
    {info : EInfo} (hinfo : edgeInfo u w = some info)
    (xu xw : 𝒜) (pu pw : Option 𝒜) :
    (spec.toPairwiseMRF edgeInfo hE vInfo ch).edgeAcceptProb u w xu xw pu pw =
      spec.localEdgeAcceptProb ch u w info xu xw pu pw := by
  have hmax : (spec.toPairwiseMRF edgeInfo hE vInfo ch).edgeMax u w =
      spec.localEdgeMax ch u w info := by
    rw [PairwiseMRF.edgeMax_eq_sup]
    change Finset.univ.sup (fun xy : 𝒜 × 𝒜 ↦
        match edgeInfo u w with
        | some info' => spec.edgeWeight ch u w info' xy.1 xy.2
        | none => 1) =
      Finset.univ.sup (fun xy : 𝒜 × 𝒜 ↦ spec.edgeWeight ch u w info xy.1 xy.2)
    simp [hinfo]
  have hfac : ∀ x y, (spec.toPairwiseMRF edgeInfo hE vInfo ch).edgeFactor u w x y =
      spec.localEdgeFactor ch u w info x y := by
    intro x y
    rw [PairwiseMRF.edgeFactor_eq_div, hmax]
    change (if spec.localEdgeMax ch u w info = 0 then 0
        else (match edgeInfo u w with
          | some info' => spec.edgeWeight ch u w info' x y
          | none => 1) / spec.localEdgeMax ch u w info) =
      spec.localEdgeFactor ch u w info x y
    simp [hinfo, localEdgeFactor]
  cases pu with
  | none =>
    cases pw with
    | none => rw [PairwiseMRF.edgeAcceptProb_none_none]; rfl
    | some sw =>
      rw [PairwiseMRF.edgeAcceptProb_none_some, hfac]; rfl
  | some su =>
    cases pw with
    | none =>
      rw [PairwiseMRF.edgeAcceptProb_some_none, hfac]; rfl
    | some sw =>
      rw [PairwiseMRF.edgeAcceptProb_some_some, hfac, hfac, hfac]; rfl

/-- Local vertex activation + proposal PMF depending only on `(ch, v, adj, vi)`. -/
noncomputable def localOptProposalPMF (spec : LocalMRFSpec n EInfo VInfo 𝒜)
    (ch v : Fin n) (adj : Fin n → Option EInfo) (vi : VInfo) : PMF (Option 𝒜) :=
  let vPMF : PMF 𝒜 :=
    PMF.normalize (fun a ↦ (spec.vertexWeight ch v adj vi a : ℝ≥0∞))
      (by
        rw [tsum_fintype, ← ENNReal.ofNNReal_finsetSum]
        exact_mod_cast (spec.vertexWeight_pos ch v adj vi).ne')
      (by
        rw [tsum_fintype, ← ENNReal.ofNNReal_finsetSum]
        exact ENNReal.coe_ne_top)
  (coinPMF (spec.actProb ch)).bind fun act ↦
    if act then vPMF.map some else PMF.pure none

theorem localOptProposalPMF_eq_optProposalPMF (spec : LocalMRFSpec n EInfo VInfo 𝒜)
    {G : SimpleGraph (Fin n)} {edgeInfo : Fin n → Fin n → Option EInfo}
    (hE : ValidEdgeInfo G edgeInfo) (vInfo : Fin n → VInfo) (ch v : Fin n) :
    spec.localOptProposalPMF ch v (edgeInfo v) (vInfo v) =
      optProposalPMF (spec.toPairwiseMRF edgeInfo hE vInfo ch)
        (spec.toPairwiseMRF_vertexWeight_pos edgeInfo hE vInfo ch) (spec.actProb ch) v := by
  ext a
  have hp := spec.actProb_le_one ch
  cases a with
  | none =>
    rw [optProposalPMF_none _ _ hp v]
    have h0 : ((PMF.normalize (fun x ↦ (spec.vertexWeight ch v (edgeInfo v) (vInfo v) x : ℝ≥0∞))
        (by
          rw [tsum_fintype, ← ENNReal.ofNNReal_finsetSum]
          exact_mod_cast (spec.vertexWeight_pos ch v (edgeInfo v) (vInfo v)).ne')
        (by
          rw [tsum_fintype, ← ENNReal.ofNNReal_finsetSum]
          exact ENNReal.coe_ne_top)).map (some : 𝒜 → Option 𝒜)) none = 0 := by
      simp [PMF.map_apply]
    simp only [localOptProposalPMF, PMF.bind_apply, tsum_fintype, Fintype.sum_bool,
      coinPMF_true hp, coinPMF_false hp, ite_true, Bool.false_eq_true, ite_false, h0,
      PMF.pure_apply, mul_zero, mul_one, zero_add]
  | some c =>
    rw [optProposalPMF_some _ _ hp v c]
    have hnone : (PMF.pure (none : Option 𝒜)) (some c) = 0 :=
      PMF.pure_apply_of_ne _ _ (Option.some_ne_none c)
    simp only [localOptProposalPMF, PMF.bind_apply, tsum_fintype, Fintype.sum_bool,
      coinPMF_true hp, coinPMF_false hp, ite_true, Bool.false_eq_true, ite_false, hnone,
      mul_zero, add_zero, pmf_map_apply_inj _ (Option.some_injective 𝒜), PMF.normalize_apply,
      tsum_fintype, div_eq_mul_inv]
    rfl

end LocalMRFSpec

/-- Message alphabet of the `O(n^{1/3})`-round `n`-chain simulation protocol:
edge annotations `Option EInfo`, `(current label, proposed label)` pairs `𝒜 × Option 𝒜`,
or rejection flags `Bool`. -/
abbrev SimMsg (EInfo 𝒜 : Type) : Type :=
  Option EInfo ⊕ (𝒜 × Option 𝒜) ⊕ Bool

/-- Explicit message-alphabet cardinality bound for Theorem 1 (`O(log n)` bits whenever
`|EInfo|, |𝒜| ≤ poly(n)`). -/
theorem card_simMsg (EInfo 𝒜 : Type) [Fintype EInfo] [Fintype 𝒜] :
    Fintype.card (SimMsg EInfo 𝒜) =
      (Fintype.card EInfo + 1) + Fintype.card 𝒜 * (Fintype.card 𝒜 + 1) + 2 := by
  simp only [SimMsg, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_bool]
  ring

section SimConstruction

/-- Strict lexicographic ordering on `Fin n` ordered first by `blockOf hn`, then by vertex ID.
Every undirected edge `{u, w}` has a unique canonical orientation `(u, w)` with `canonLt hn u w`
and `blockOf hn u ≤ blockOf hn w`. -/
private noncomputable abbrev canonLt {n : ℕ} (hn : 1 ≤ n) (u w : Fin n) : Prop :=
  blockOf hn u < blockOf hn w ∨ (blockOf hn u = blockOf hn w ∧ u < w)

private theorem canonLt_irrefl {n : ℕ} (hn : 1 ≤ n) (u : Fin n) : ¬ canonLt hn u u := by
  rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h

private theorem canonLt_asymm {n : ℕ} (hn : 1 ≤ n) {u w : Fin n}
    (h1 : canonLt hn u w) (h2 : canonLt hn w u) : False := by
  rcases h1 with h1 | ⟨heq1, h1⟩ <;> rcases h2 with h2 | ⟨heq2, h2⟩
  · exact lt_asymm h1 h2
  · rw [heq2] at h1; exact lt_irrefl _ h1
  · rw [heq1] at h2; exact lt_irrefl _ h2
  · exact lt_asymm h1 h2

private theorem canonLt_or_of_ne {n : ℕ} (hn : 1 ≤ n) {u w : Fin n} (hne : u ≠ w) :
    canonLt hn u w ∨ canonLt hn w u := by
  rcases lt_trichotomy (blockOf hn u) (blockOf hn w) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_trichotomy u w with h' | h' | h'
    · exact Or.inl (Or.inr ⟨h, h'⟩)
    · exact absurd h' hne
    · exact Or.inr (Or.inr ⟨h.symm, h'⟩)
  · exact Or.inr (Or.inl h)

private theorem blockOf_le_of_canonLt {n : ℕ} (hn : 1 ≤ n) {u w : Fin n} (h : canonLt hn u w) :
    blockOf hn u ≤ blockOf hn w := by
  rcases h with h | ⟨heq, _⟩
  · exact le_of_lt h
  · exact le_of_eq heq

/-- Index of all edge-acceptance coins owned by subcube machine `M : Fin n`: canonical pairs
`(u, w)` (`canonLt hn u w`) and chains `ch` whose subcube machine equals `M`. -/
private noncomputable def SubcubeCoinKey {n : ℕ} (hn : 1 ≤ n) (EInfo 𝒜 : Type) (M : Fin n) : Type :=
  {t : (Fin n × Fin n) × Fin n × EInfo × 𝒜 × 𝒜 × Option 𝒜 × Option 𝒜 //
    canonLt hn t.1.1 t.1.2 ∧
    M = subcubeMachine (blockOf hn t.1.1) (blockOf hn t.1.2) (blockOf hn t.2.1)}

private noncomputable instance instFiniteSubcubeCoinKey {n : ℕ} (hn : 1 ≤ n)
    (EInfo 𝒜 : Type) [Finite EInfo] [Finite 𝒜] (M : Fin n) :
    Finite (SubcubeCoinKey hn EInfo 𝒜 M) := by
  unfold SubcubeCoinKey
  exact inferInstance

/-- Independent coin probability at `SubcubeCoinKey`. -/
private noncomputable def subcubeCoinProb {n : ℕ} (hn : 1 ≤ n) {EInfo VInfo 𝒜 : Type}
    [Fintype 𝒜] (spec : LocalMRFSpec n EInfo VInfo 𝒜) (M : Fin n)
    (k : SubcubeCoinKey hn EInfo 𝒜 M) : ℝ≥0 :=
  spec.localEdgeAcceptProb k.1.2.1 k.1.1.1 k.1.1.2 k.1.2.2.1 k.1.2.2.2.1 k.1.2.2.2.2.1
    k.1.2.2.2.2.2.1 k.1.2.2.2.2.2.2

/-- Extract `(u, w, ch)` from any valid `SubcubeCoinKey`. -/
private noncomputable def subcubeCoinKeyTriple {n : ℕ} (hn : 1 ≤ n) {EInfo 𝒜 : Type}
    (M : Fin n) (k : SubcubeCoinKey hn EInfo 𝒜 M) : Fin n × Fin n × Fin n :=
  (k.1.1.1, k.1.1.2, k.1.2.1)

/-- Construct the `SubcubeCoinKey` at machine `M` for canonical edge `(u, w)` and chain `ch`. -/
private noncomputable def mkSubcubeCoinKey {n : ℕ} (hn : 1 ≤ n) {EInfo 𝒜 : Type}
    {M : Fin n} (u w ch : Fin n) (hlt : canonLt hn u w)
    (hM : M = subcubeMachine (blockOf hn u) (blockOf hn w) (blockOf hn ch))
    (info : EInfo) (xu xw : 𝒜) (pu pw : Option 𝒜) : SubcubeCoinKey hn EInfo 𝒜 M :=
  ⟨((u, w), ch, info, xu, xw, pu, pw), hlt, hM⟩

private theorem subcubeCoinProb_mk {n : ℕ} (hn : 1 ≤ n) {EInfo VInfo 𝒜 : Type}
    [Fintype 𝒜] (spec : LocalMRFSpec n EInfo VInfo 𝒜)
    {M : Fin n} (u w ch : Fin n) (hlt : canonLt hn u w)
    (hM : M = subcubeMachine (blockOf hn u) (blockOf hn w) (blockOf hn ch))
    (info : EInfo) (xu xw : 𝒜) (pu pw : Option 𝒜) :
    subcubeCoinProb hn spec M (mkSubcubeCoinKey hn u w ch hlt hM info xu xw pu pw) =
      spec.localEdgeAcceptProb ch u w info xu xw pu pw :=
  rfl

private theorem subcubeCoinKeyTriple_mk {n : ℕ} (hn : 1 ≤ n) {EInfo 𝒜 : Type}
    {M : Fin n} (u w ch : Fin n) (hlt : canonLt hn u w)
    (hM : M = subcubeMachine (blockOf hn u) (blockOf hn w) (blockOf hn ch))
    (info : EInfo) (xu xw : 𝒜) (pu pw : Option 𝒜) :
    subcubeCoinKeyTriple hn M (mkSubcubeCoinKey hn u w ch hlt hM info xu xw pu pw) =
      (u, w, ch) :=
  rfl

/-- Helper reading the single coin for canonical edge `(u, w)` (`canonLt hn u w`) and chain `ch`
at machine `M = subcubeMachine (blockOf hn u) (blockOf hn w) (blockOf hn ch)`. -/
private noncomputable def readSubcubeCoin {n : ℕ} (hn : 1 ≤ n) {EInfo 𝒜 : Type}
    {M : Fin n} (coins : SubcubeCoinKey hn EInfo 𝒜 M → Bool)
    (u w ch : Fin n) (hlt : canonLt hn u w)
    (hM : M = subcubeMachine (blockOf hn u) (blockOf hn w) (blockOf hn ch))
    (info : EInfo) (xu xw : 𝒜) (pu pw : Option 𝒜) : Bool :=
  coins (mkSubcubeCoinKey hn u w ch hlt hM info xu xw pu pw)

private theorem readSubcubeCoin_eq_of_eq {n : ℕ} (hn : 1 ≤ n) {EInfo 𝒜 : Type}
    {M₁ M₂ : Fin n} (hEq : M₁ = M₂) (coins : ∀ v, SubcubeCoinKey hn EInfo 𝒜 v → Bool)
    (u w ch : Fin n) (hlt : canonLt hn u w)
    (hM₁ : M₁ = subcubeMachine (blockOf hn u) (blockOf hn w) (blockOf hn ch))
    (hM₂ : M₂ = subcubeMachine (blockOf hn u) (blockOf hn w) (blockOf hn ch))
    (info : EInfo) (xu xw : 𝒜) (pu pw : Option 𝒜) :
    readSubcubeCoin hn (coins M₁) u w ch hlt hM₁ info xu xw pu pw =
      readSubcubeCoin hn (coins M₂) u w ch hlt hM₂ info xu xw pu pw := by
  subst hEq; rfl

private theorem exists_canon_pair {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (e : {e : Sym2 (Fin n) // e ∈ G.edgeFinset}) :
    ∃ p : Fin n × Fin n, canonLt hn p.1 p.2 ∧ s(p.1, p.2) = e.1 := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ a b =>
    have hadj : G.Adj a b := G.mem_edgeSet.mp (G.mem_edgeFinset.mp he)
    rcases canonLt_or_of_ne hn (G.ne_of_adj hadj) with h | h
    · exact ⟨(a, b), h, rfl⟩
    · exact ⟨(b, a), h, Sym2.eq_swap⟩

private noncomputable def canonPair {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (e : {e : Sym2 (Fin n) // e ∈ G.edgeFinset}) : Fin n × Fin n :=
  (exists_canon_pair hn G e).choose

private theorem canonPair_lt {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (e : {e : Sym2 (Fin n) // e ∈ G.edgeFinset}) :
    canonLt hn (canonPair hn G e).1 (canonPair hn G e).2 :=
  (exists_canon_pair hn G e).choose_spec.1

private theorem canonPair_mk {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (e : {e : Sym2 (Fin n) // e ∈ G.edgeFinset}) :
    s((canonPair hn G e).1, (canonPair hn G e).2) = e.1 :=
  (exists_canon_pair hn G e).choose_spec.2

private theorem canonPair_eq {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {a b : Fin n} (hab : G.Adj a b) (hlt : canonLt hn a b) :
    canonPair hn G ⟨s(a, b), G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hab)⟩ = (a, b) := by
  have hs := Sym2.eq_iff.mp (canonPair_mk hn G
    ⟨s(a, b), G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hab)⟩)
  rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Prod.ext h1 h2
  · exfalso
    have hlt' := canonPair_lt hn G ⟨s(a, b), G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hab)⟩
    rw [h1, h2] at hlt'
    exact canonLt_asymm hn hlt hlt'

/-- Per-vertex input type for `simulateNChainsStep`: local edges `edgeInfo v`, vertex data
`vInfo v`, and current labels `X v : Fin n → 𝒜` across all `n` chains. -/
abbrev SimInput (n : ℕ) (EInfo VInfo 𝒜 : Type) : Type :=
  (Fin n → Option EInfo) × VInfo × (Fin n → 𝒜)

/-- Local subcube table computation at machine `M`: given received `adjM`, `xσ₁` (for block `x`),
`xσ₂` (for block `y`), and `M`'s pre-flipped coins, compute the pair `(R_fwd, R_rev)` of boolean
rejection tables for `twoHopAggregate` and `twoHopAggregateT`. -/
private noncomputable def computeSubcubeRejections {n : ℕ} (hn : 1 ≤ n) {EInfo 𝒜 : Type}
    (M : Fin n) (adjM : Fin n → Fin n → Option EInfo)
    (xσ₁ xσ₂ : Fin n → Fin n → 𝒜 × Option 𝒜)
    (coins : SubcubeCoinKey hn EInfo 𝒜 M → Bool) :
    (Fin n → Fin n → Bool) × (Fin n → Fin n → Bool) :=
  match machineTriple hn M with
  | none => (fun _ _ ↦ false, fun _ _ ↦ false)
  | some (x, y, z) =>
    if x ≤ y then
      let rfwd (u ch : Fin n) : Bool :=
        if blockOf hn u = x then
          if blockOf hn ch = z then
            decide (∃ w : Fin n, blockOf hn w = y ∧
              if hlt : canonLt hn u w then
                if hM : M = subcubeMachine (blockOf hn u) (blockOf hn w) (blockOf hn ch) then
                  match adjM u w with
                  | none => false
                  | some info =>
                    !readSubcubeCoin hn coins u w ch hlt hM info
                      (xσ₁ u ch).1 (xσ₂ w ch).1 (xσ₁ u ch).2 (xσ₂ w ch).2
                else false
              else if hlt' : canonLt hn w u then
                if hM : M = subcubeMachine (blockOf hn w) (blockOf hn u) (blockOf hn ch) then
                  match adjM w u with
                  | none => false
                  | some info =>
                    !readSubcubeCoin hn coins w u ch hlt' hM info
                      (xσ₁ w ch).1 (xσ₂ u ch).1 (xσ₁ w ch).2 (xσ₂ u ch).2
                else false
              else false)
          else false
        else false
      let rrev (w ch : Fin n) : Bool :=
        if hlt_xy : x < y then
          if hw : blockOf hn w = y then
            if blockOf hn ch = z then
              decide (∃ u : Fin n, ∃ hu : blockOf hn u = x,
                if hM : M = subcubeMachine (blockOf hn u) (blockOf hn w) (blockOf hn ch) then
                  match adjM u w with
                  | none => false
                  | some info =>
                    !readSubcubeCoin hn coins u w ch (Or.inl (hu.symm ▸ hw.symm ▸ hlt_xy)) hM
                      info (xσ₁ u ch).1 (xσ₂ w ch).1 (xσ₁ u ch).2 (xσ₂ w ch).2
                else false)
            else false
          else false
        else false
      (rfwd, rrev)
    else
      (fun _ _ ↦ false, fun _ _ ↦ false)

/-- **Theorem 1 protocol (`simulateNChainsStep`, Section 3.2, lines 233–249)**:
explicit `40 + 320 * ⌊n^{1/3}⌋`-round randomized Congested Clique protocol simulating one exact
transition of `n` independent parallel Distributed Metropolis-Hastings chains. -/
noncomputable def simulateNChainsStep {n : ℕ} (hn : 1 ≤ n)
    {EInfo VInfo 𝒜 : Type} [Fintype EInfo] [Fintype VInfo] [Fintype 𝒜] [Inhabited 𝒜]
    (spec : LocalMRFSpec n EInfo VInfo 𝒜) :
    RandCCProtocol.{0, 0, 0, 0, 0} n (fun _ ↦ SimInput n EInfo VInfo 𝒜)
      (SimMsg EInfo 𝒜) (fun _ ↦ SimInput n EInfo VInfo 𝒜) :=
  let _ : Inhabited (Option EInfo) := ⟨none⟩
  let _ : Inhabited (𝒜 × Option 𝒜) := ⟨(default, none)⟩
  let slotX : Fin (cubeRoot n) × Fin (cubeRoot n) × Fin (cubeRoot n) → Fin (cubeRoot n) :=
    fun xyz ↦ xyz.1
  let slotY : Fin (cubeRoot n) × Fin (cubeRoot n) × Fin (cubeRoot n) → Fin (cubeRoot n) :=
    fun xyz ↦ xyz.2.1
  let slotZ : Fin (cubeRoot n) × Fin (cubeRoot n) × Fin (cubeRoot n) → Fin (cubeRoot n) :=
    fun xyz ↦ xyz.2.2
  let encE : Option EInfo → SimMsg EInfo 𝒜 := Sum.inl
  let decE : SimMsg EInfo 𝒜 → Option EInfo := fun m ↦ m.elim id (fun _ ↦ none)
  let encX : 𝒜 × Option 𝒜 → SimMsg EInfo 𝒜 := fun x ↦ Sum.inr (Sum.inl x)
  let decX : SimMsg EInfo 𝒜 → 𝒜 × Option 𝒜 :=
    fun m ↦ m.elim (fun _ ↦ (default, none)) (fun m' ↦ m'.elim id (fun _ ↦ (default, none)))
  let encB : Bool → SimMsg EInfo 𝒜 := fun b ↦ Sum.inr (Sum.inr b)
  let decB : SimMsg EInfo 𝒜 → Bool :=
    fun m ↦ m.elim (fun _ ↦ false) (fun m' ↦ m'.elim (fun _ ↦ false) id)
  let PropTape := (Fin n → Option EInfo) → VInfo → Fin n → Option 𝒜
  let RandV (v : Fin n) := PropTape × (SubcubeCoinKey hn EInfo 𝒜 v → Bool)
  -- Phase 1: distribute `adj` to `(x, y)` subcubes.
  let p1 : CCProtocol.{0, 0, 0, 0} n (fun v ↦ SimInput n EInfo VInfo 𝒜 × RandV v)
      (SimMsg EInfo 𝒜)
      (fun v ↦ (SimInput n EInfo VInfo 𝒜 × RandV v) × (Fin n → Fin n → Option EInfo)) :=
    ((twoHopDistribute hn (α := Option EInfo) slotX slotY).mapMsg encE decE).comapInput
      (fun _ st ↦ st.1.1) |>.withInput
  -- Phase 2: distribute `(X, σ)` to `(x, z)` subcubes.
  let p2 : CCProtocol.{0, 0, 0, 0} n
      (fun v ↦ (SimInput n EInfo VInfo 𝒜 × RandV v) × (Fin n → Fin n → Option EInfo))
      (SimMsg EInfo 𝒜)
      (fun v ↦ ((SimInput n EInfo VInfo 𝒜 × RandV v) × (Fin n → Fin n → Option EInfo)) ×
        (Fin n → Fin n → 𝒜 × Option 𝒜)) :=
    ((twoHopDistribute hn (α := 𝒜 × Option 𝒜) slotX slotZ).mapMsg encX decX).comapInput
      (fun _ st ch ↦ (st.1.1.2.2 ch, st.1.2.1 st.1.1.1 st.1.1.2.1 ch)) |>.withInput
  -- Phase 3: distribute `(X, σ)` to `(y, z)` subcubes.
  let p3 : CCProtocol.{0, 0, 0, 0} n
      (fun v ↦ ((SimInput n EInfo VInfo 𝒜 × RandV v) × (Fin n → Fin n → Option EInfo)) ×
        (Fin n → Fin n → 𝒜 × Option 𝒜))
      (SimMsg EInfo 𝒜)
      (fun v ↦ (((SimInput n EInfo VInfo 𝒜 × RandV v) × (Fin n → Fin n → Option EInfo)) ×
        (Fin n → Fin n → 𝒜 × Option 𝒜)) × (Fin n → Fin n → 𝒜 × Option 𝒜)) :=
    ((twoHopDistribute hn (α := 𝒜 × Option 𝒜) slotY slotZ).mapMsg encX decX).comapInput
      (fun _ st ch ↦ (st.1.1.1.2.2 ch, st.1.1.2.1 st.1.1.1.1 st.1.1.1.2.1 ch)) |>.withInput
  -- Local subcube compression into `(R_fwd, R_rev)`.
  let p3' := p3.mapOut fun v st ↦
    (st.1.1.1, computeSubcubeRejections hn v st.1.1.2 st.1.2 st.2 st.1.1.1.2.2)
  -- Phase 4: aggregate `R_fwd` along `y`-axis.
  let p4 : CCProtocol.{0, 0, 0, 0} n
      (fun v ↦ (SimInput n EInfo VInfo 𝒜 × RandV v) ×
        ((Fin n → Fin n → Bool) × (Fin n → Fin n → Bool)))
      (SimMsg EInfo 𝒜)
      (fun v ↦ ((SimInput n EInfo VInfo 𝒜 × RandV v) ×
        ((Fin n → Fin n → Bool) × (Fin n → Fin n → Bool))) × (Fin n → Bool)) :=
    ((twoHopAggregate hn (· || ·) false).mapMsg encB decB).comapInput
      (fun _ st ↦ st.2.1) |>.withInput
  -- Phase 5: aggregate `R_rev` along `x`-axis via `twoHopAggregateT`, then update labels locally.
  let p5 : CCProtocol.{0, 0, 0, 0} n
      (fun v ↦ ((SimInput n EInfo VInfo 𝒜 × RandV v) ×
        ((Fin n → Fin n → Bool) × (Fin n → Fin n → Bool))) × (Fin n → Bool))
      (SimMsg EInfo 𝒜)
      (fun _ ↦ SimInput n EInfo VInfo 𝒜) :=
    (((twoHopAggregateT hn (· || ·) false).mapMsg encB decB).comapInput
      (fun _ st ↦ st.1.2.2) |>.withInput).mapOut fun _ st ↦
        let inp := st.1.1.1.1
        let σv := st.1.1.1.2.1 inp.1 inp.2.1
        let rejFwd := st.1.2
        let rejRev := st.2
        (inp.1, inp.2.1, fun ch ↦
          match σv ch with
          | none => inp.2.2 ch
          | some c => if !(rejFwd ch || rejRev ch) then c else inp.2.2 ch)
  { Rand := RandV
    finiteRand := fun v ↦
      let _ := instFiniteSubcubeCoinKey hn EInfo 𝒜 v
      inferInstanceAs (Finite (PropTape × (SubcubeCoinKey hn EInfo 𝒜 v → Bool)))
    randPMF := fun v ↦
      let propPMF : PMF PropTape :=
        pi fun adj ↦ pi fun vi ↦ pi fun ch ↦ spec.localOptProposalPMF ch v adj vi
      let coinPMF' : PMF (SubcubeCoinKey hn EInfo 𝒜 v → Bool) :=
        let _ := instFiniteSubcubeCoinKey hn EInfo 𝒜 v
        let _ := Fintype.ofFinite (SubcubeCoinKey hn EInfo 𝒜 v)
        pi fun k ↦ coinPMF (subcubeCoinProb hn spec v k)
      propPMF.bind fun pt ↦ coinPMF'.map (pt, ·)
    protocol := (((p1.seq p2).seq p3').seq p4).seq p5 }

theorem simulateNChainsStep_rounds {n : ℕ} (hn : 1 ≤ n)
    {EInfo VInfo 𝒜 : Type} [Fintype EInfo] [Fintype VInfo] [Fintype 𝒜] [Inhabited 𝒜]
    (spec : LocalMRFSpec n EInfo VInfo 𝒜) :
    (simulateNChainsStep hn spec).rounds = 40 + 320 * cubeRoot n := by
  rw [RandCCProtocol.rounds_eq]
  dsimp only [simulateNChainsStep]
  rw [CCProtocol.rounds_seq, CCProtocol.rounds_seq, CCProtocol.rounds_seq, CCProtocol.rounds_seq,
    CCProtocol.rounds_mapOut, CCProtocol.rounds_withInput, CCProtocol.rounds_comapInput,
    CCProtocol.rounds_mapMsg, CCProtocol.rounds_withInput, CCProtocol.rounds_comapInput,
    CCProtocol.rounds_mapMsg, CCProtocol.rounds_mapOut, CCProtocol.rounds_withInput,
    CCProtocol.rounds_comapInput, CCProtocol.rounds_mapMsg, CCProtocol.rounds_withInput,
    CCProtocol.rounds_comapInput, CCProtocol.rounds_mapMsg, CCProtocol.rounds_withInput,
    CCProtocol.rounds_comapInput, CCProtocol.rounds_mapMsg, twoHopDistribute_rounds,
    twoHopDistribute_rounds, twoHopDistribute_rounds, twoHopAggregate_rounds,
    twoHopAggregateT_rounds]
  omega

theorem simulateNChainsStep_rounds_le {n : ℕ} (hn : 1 ≤ n)
    {EInfo VInfo 𝒜 : Type} [Fintype EInfo] [Fintype VInfo] [Fintype 𝒜] [Inhabited 𝒜]
    (spec : LocalMRFSpec n EInfo VInfo 𝒜) :
    ((simulateNChainsStep hn spec).rounds : ℝ) ≤ 40 + 320 * (n : ℝ) ^ ((1 : ℝ) / 3) := by
  rw [simulateNChainsStep_rounds]
  push_cast
  linarith [cubeRoot_le_rpow n]

private theorem fold_or_eq_true_iff {ι : Type*} [Fintype ι] (f : ι → Bool) :
    Finset.univ.fold (· || ·) false f = true ↔ ∃ i : ι, f i = true := by
  have hgen : ∀ (s : Finset ι), s.fold (· || ·) false f = true ↔ ∃ i ∈ s, f i = true := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.fold_cons ha, Bool.or_eq_true, ih]
      simp [Finset.mem_cons]
  simpa using hgen Finset.univ

/-- Exact deterministic semantics of one run of `simulateNChainsStep` for fixed random tapes:
it matches `applyMHUpdate` on every chain `ch` using the single canonical subcube coin per
undirected edge `e ∈ G.edgeFinset`. -/
private theorem simulateNChainsStep_det_eq {n : ℕ} (hn : 1 ≤ n)
    {EInfo VInfo 𝒜 : Type} [Fintype EInfo] [Fintype VInfo] [Fintype 𝒜] [Inhabited 𝒜]
    (spec : LocalMRFSpec n EInfo VInfo 𝒜)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (edgeInfo : Fin n → Fin n → Option EInfo) (hE : ValidEdgeInfo G edgeInfo)
    (vInfo : Fin n → VInfo) (X : Fin n → Fin n → 𝒜)
    (t : ∀ v : Fin n,
      ((Fin n → Option EInfo) → VInfo → Fin n → Option 𝒜) ×
        (SubcubeCoinKey hn EInfo 𝒜 v → Bool)) :
    let σ : Fin n → Fin n → Option 𝒜 := fun ch v ↦ (t v).1 (edgeInfo v) (vInfo v) ch
    let edgeAcc (ch : Fin n) (e : {e : Sym2 (Fin n) // e ∈ G.edgeFinset}) : Bool :=
      let u := (canonPair hn G e).1
      let w := (canonPair hn G e).2
      let hlt : canonLt hn u w := canonPair_lt hn G e
      let M := subcubeMachine (blockOf hn u) (blockOf hn w) (blockOf hn ch)
      let hadj : G.Adj u w := G.mem_edgeSet.mp (canonPair_mk hn G e ▸ G.mem_edgeFinset.mp e.2)
      let hsome : (edgeInfo u w).isSome := (hE.isSome_iff u w).mpr hadj
      let info := (edgeInfo u w).get hsome
      readSubcubeCoin hn (t M).2 u w ch hlt rfl info (X ch u) (X ch w) (σ ch u) (σ ch w)
    (simulateNChainsStep hn spec).protocol.run
        (fun v ↦ ((edgeInfo v, vInfo v, fun ch ↦ X ch v), t v)) =
      fun v ↦ (edgeInfo v, vInfo v, fun ch ↦ applyMHUpdate G (X ch) (σ ch) (edgeAcc ch) v) := by
  classical
  intro σ edgeAcc
  -- Helper: canonical edge lookup for an ordered adjacent pair `(a, b)` with `canonLt hn a b`.
  have hedgeAcc_canon : ∀ (ch a b : Fin n) (hab : G.Adj a b) (hlt : canonLt hn a b)
      (info : EInfo) (hinfo : edgeInfo a b = some info),
      edgeAcc ch ⟨s(a, b), G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hab)⟩ =
        readSubcubeCoin hn (t (subcubeMachine (blockOf hn a) (blockOf hn b) (blockOf hn ch))).2
          a b ch hlt rfl info (X ch a) (X ch b) (σ ch a) (σ ch b) := by
    intro ch a b hab hlt info hinfo
    dsimp only [edgeAcc]
    have hcp : canonPair hn G ⟨s(a, b), G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hab)⟩ = (a, b) :=
      canonPair_eq hn G hab hlt
    have hgen : ∀ (p : Fin n × Fin n) (hp : p = (a, b))
        (hlt_p : canonLt hn p.1 p.2) (hsome_p : (edgeInfo p.1 p.2).isSome),
        readSubcubeCoin hn
            (t (subcubeMachine (blockOf hn p.1) (blockOf hn p.2) (blockOf hn ch))).2
            p.1 p.2 ch hlt_p rfl ((edgeInfo p.1 p.2).get hsome_p)
            (X ch p.1) (X ch p.2) (σ ch p.1) (σ ch p.2) =
          readSubcubeCoin hn (t (subcubeMachine (blockOf hn a) (blockOf hn b) (blockOf hn ch))).2
            a b ch hlt rfl info (X ch a) (X ch b) (σ ch a) (σ ch b) := by
      rintro ⟨p1, p2⟩ hp hlt_p hsome_p
      cases hp
      have hget : (edgeInfo a b).get hsome_p = info := by simp [hinfo]
      simp only [hget]
    exact hgen (canonPair hn G ⟨s(a, b), G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hab)⟩) hcp _ _
  -- Unroll the 5 deterministic phases of `simulateNChainsStep.protocol.run`.
  funext u
  dsimp only [simulateNChainsStep]
  rw [CCProtocol.run_seq, CCProtocol.run_seq, CCProtocol.run_seq, CCProtocol.run_seq,
    CCProtocol.run_mapOut, CCProtocol.run_withInput, CCProtocol.run_comapInput,
    CCProtocol.run_mapMsg _ _ _ (fun _ ↦ rfl), CCProtocol.run_withInput, CCProtocol.run_comapInput,
    CCProtocol.run_mapMsg _ _ _ (fun _ ↦ rfl), CCProtocol.run_mapOut, CCProtocol.run_withInput,
    CCProtocol.run_comapInput, CCProtocol.run_mapMsg _ _ _ (fun _ ↦ rfl),
    CCProtocol.run_withInput, CCProtocol.run_comapInput,
    CCProtocol.run_mapMsg _ _ _ (fun _ ↦ rfl), CCProtocol.run_withInput, CCProtocol.run_comapInput,
    CCProtocol.run_mapMsg _ _ _ (fun _ ↦ rfl)]
  refine Prod.ext rfl (Prod.ext rfl (funext fun ch ↦ ?_))
  dsimp only
  cases hσu : σ ch u with
  | none =>
    rw [applyMHUpdate_apply_none G (X ch) (σ ch) (edgeAcc ch) hσu]
    change (match σ ch u with | none => X ch u | some c => _) = X ch u
    rw [hσu]
  | some c =>
    rw [applyMHUpdate_apply_some G (X ch) (σ ch) (edgeAcc ch) hσu]
    let _ : Inhabited (Option EInfo) := ⟨none⟩
    let _ : Inhabited (𝒜 × Option 𝒜) := ⟨(default, none)⟩
    let adjDist := (twoHopDistribute hn (α := Option EInfo) (fun xyz ↦ xyz.1)
      (fun xyz ↦ xyz.2.1)).run edgeInfo
    let xσ1Dist := (twoHopDistribute hn (α := 𝒜 × Option 𝒜) (fun xyz ↦ xyz.1)
      (fun xyz ↦ xyz.2.2)).run (fun v ch' ↦ (X ch' v, σ ch' v))
    let xσ2Dist := (twoHopDistribute hn (α := 𝒜 × Option 𝒜) (fun xyz ↦ xyz.2.1)
      (fun xyz ↦ xyz.2.2)).run (fun v ch' ↦ (X ch' v, σ ch' v))
    change (match σ ch u with
      | none => X ch u
      | some c' =>
        if !(
          (twoHopAggregate hn (· || ·) false).run
            (fun M ↦ (computeSubcubeRejections hn M (adjDist M) (xσ1Dist M) (xσ2Dist M) (t M).2).1)
            u ch ||
          (twoHopAggregateT hn (· || ·) false).run
            (fun M ↦ (computeSubcubeRejections hn M (adjDist M) (xσ1Dist M) (xσ2Dist M) (t M).2).2)
            u ch) then c' else X ch u) = _
    rw [hσu]
    dsimp only
    rw [twoHopAggregate_correct, twoHopAggregateT_correct]
    -- Show `!(rejFwd || rejRev) = true ↔ ∀ w (hw : G.Adj u w), edgeAcc ch ⟨s(u, w), _⟩ = true`.
    have hiff :
        ((!(Finset.univ.fold (· || ·) false (fun y : Fin (cubeRoot n) ↦
              (computeSubcubeRejections hn (subcubeMachine (blockOf hn u) y (blockOf hn ch))
                (adjDist (subcubeMachine (blockOf hn u) y (blockOf hn ch)))
                (xσ1Dist (subcubeMachine (blockOf hn u) y (blockOf hn ch)))
                (xσ2Dist (subcubeMachine (blockOf hn u) y (blockOf hn ch)))
                (t (subcubeMachine (blockOf hn u) y (blockOf hn ch))).2).1 u ch) ||
            Finset.univ.fold (· || ·) false (fun x : Fin (cubeRoot n) ↦
              (computeSubcubeRejections hn (subcubeMachine x (blockOf hn u) (blockOf hn ch))
                (adjDist (subcubeMachine x (blockOf hn u) (blockOf hn ch)))
                (xσ1Dist (subcubeMachine x (blockOf hn u) (blockOf hn ch)))
                (xσ2Dist (subcubeMachine x (blockOf hn u) (blockOf hn ch)))
                (t (subcubeMachine x (blockOf hn u) (blockOf hn ch))).2).2 u ch))) = true) ↔
        (∀ w : Fin n, (hw : G.Adj u w) →
          edgeAcc ch ⟨s(u, w), G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hw)⟩ = true) := by
      rw [Bool.not_eq_true', Bool.or_eq_false_iff, ← Bool.not_eq_true, ← Bool.not_eq_true,
        fold_or_eq_true_iff, fold_or_eq_true_iff]
      push Not
      constructor
      · rintro ⟨hfwd, hrev⟩ w huw
        have hsome : (edgeInfo u w).isSome := (hE.isSome_iff u w).mpr huw
        set info := (edgeInfo u w).get hsome
        have hinfo : edgeInfo u w = some info := (Option.some_get hsome).symm
        have hinfo_symm : edgeInfo w u = some info := (hE.symm u w).trans hinfo
        rcases canonLt_or_of_ne hn (G.ne_of_adj huw) with hlt | hlt
        · -- `canonLt hn u w`: checked in `hfwd (blockOf hn w)`!
          have hxy : blockOf hn u ≤ blockOf hn w := blockOf_le_of_canonLt hn hlt
          have hM := hfwd (blockOf hn w)
          rw [hedgeAcc_canon ch u w huw hlt info hinfo]
          by_contra hfalse
          have hbf : readSubcubeCoin hn
              (t (subcubeMachine (blockOf hn u) (blockOf hn w) (blockOf hn ch))).2
              u w ch hlt rfl info (X ch u) (X ch w) (σ ch u) (σ ch w) = false :=
            Bool.eq_false_iff.mpr hfalse
          apply hM
          unfold computeSubcubeRejections
          rw [machineTriple_subcubeMachine hn]
          simp only [ite_eq_left hxy, ite_true, decide_eq_true_eq]
          refine ⟨w, rfl, ?_⟩
          rw [dite_eq_left hlt, dite_eq_left rfl]
          dsimp only [adjDist, xσ1Dist, xσ2Dist]
          rw [twoHopDistribute_correct hn (fun xyz ↦ xyz.1) (fun xyz ↦ xyz.2.1) edgeInfo
              (blockOf hn u) (blockOf hn w) (blockOf hn ch) u w rfl rfl,
            twoHopDistribute_correct hn (fun xyz ↦ xyz.1) (fun xyz ↦ xyz.2.2)
              (fun v ch' ↦ (X ch' v, σ ch' v))
              (blockOf hn u) (blockOf hn w) (blockOf hn ch) u ch rfl rfl,
            twoHopDistribute_correct hn (fun xyz ↦ xyz.2.1) (fun xyz ↦ xyz.2.2)
              (fun v ch' ↦ (X ch' v, σ ch' v))
              (blockOf hn u) (blockOf hn w) (blockOf hn ch) w ch rfl rfl, hinfo]
          simp [hbf]
        · -- `canonLt hn w u`: either `blockOf w = blockOf u` or `blockOf w < blockOf u`.
          have hsym_acc : edgeAcc ch ⟨s(u, w), G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr huw)⟩ =
              edgeAcc ch ⟨s(w, u), G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr huw.symm)⟩ := by
            congr 1; exact Subtype.ext Sym2.eq_swap
          rw [hsym_acc, hedgeAcc_canon ch w u huw.symm hlt info hinfo_symm]
          by_contra hfalse
          have hbf : readSubcubeCoin hn
              (t (subcubeMachine (blockOf hn w) (blockOf hn u) (blockOf hn ch))).2
              w u ch hlt rfl info (X ch w) (X ch u) (σ ch w) (σ ch u) = false :=
            Bool.eq_false_iff.mpr hfalse
          rcases hlt with hblt | ⟨hbeq, hwult⟩
          · -- Strict block inequality `blockOf w < blockOf u`: caught by `hrev (blockOf hn w)`.
            have hM := hrev (blockOf hn w)
            apply hM
            unfold computeSubcubeRejections
            rw [machineTriple_subcubeMachine hn]
            simp only [ite_eq_left (le_of_lt hblt), dite_eq_left hblt, dite_true, ite_true,
              decide_eq_true_eq]
            refine ⟨w, rfl, ?_⟩
            rw [dite_eq_left rfl]
            dsimp only [adjDist, xσ1Dist, xσ2Dist]
            rw [twoHopDistribute_correct hn (fun xyz ↦ xyz.1) (fun xyz ↦ xyz.2.1) edgeInfo
                (blockOf hn w) (blockOf hn u) (blockOf hn ch) w u rfl rfl,
              twoHopDistribute_correct hn (fun xyz ↦ xyz.1) (fun xyz ↦ xyz.2.2)
                (fun v ch' ↦ (X ch' v, σ ch' v))
                (blockOf hn w) (blockOf hn u) (blockOf hn ch) w ch rfl rfl,
              twoHopDistribute_correct hn (fun xyz ↦ xyz.2.1) (fun xyz ↦ xyz.2.2)
                (fun v ch' ↦ (X ch' v, σ ch' v))
                (blockOf hn w) (blockOf hn u) (blockOf hn ch) u ch rfl rfl, hinfo_symm]
            simp [hbf]
          · -- Same block `blockOf w = blockOf u` and `w < u`: caught by `hfwd (blockOf hn u)`.
            have hM := hfwd (blockOf hn u)
            apply hM
            unfold computeSubcubeRejections
            rw [machineTriple_subcubeMachine hn]
            simp only [ite_eq_left (le_refl (blockOf hn u)), ite_true, decide_eq_true_eq]
            refine ⟨w, hbeq, ?_⟩
            have hlt_wu : canonLt hn w u := Or.inr ⟨hbeq, hwult⟩
            have hnotlt : ¬ canonLt hn u w := fun h ↦ canonLt_asymm hn h hlt_wu
            rw [dite_eq_right hnotlt, dite_eq_left hlt_wu, dite_eq_left (by rw [hbeq])]
            dsimp only [adjDist, xσ1Dist, xσ2Dist]
            rw [twoHopDistribute_correct hn (fun xyz ↦ xyz.1) (fun xyz ↦ xyz.2.1) edgeInfo
                (blockOf hn u) (blockOf hn u) (blockOf hn ch) w u hbeq rfl,
              twoHopDistribute_correct hn (fun xyz ↦ xyz.1) (fun xyz ↦ xyz.2.2)
                (fun v ch' ↦ (X ch' v, σ ch' v))
                (blockOf hn u) (blockOf hn u) (blockOf hn ch) w ch hbeq rfl,
              twoHopDistribute_correct hn (fun xyz ↦ xyz.2.1) (fun xyz ↦ xyz.2.2)
                (fun v ch' ↦ (X ch' v, σ ch' v))
                (blockOf hn u) (blockOf hn u) (blockOf hn ch) u ch rfl rfl, hinfo_symm]
            have hbf' : readSubcubeCoin hn
                (t (subcubeMachine (blockOf hn u) (blockOf hn u) (blockOf hn ch))).2 w u ch
                hlt_wu (by rw [hbeq]) info (X ch w) (X ch u) (σ ch w) (σ ch u) = false :=
              (readSubcubeCoin_eq_of_eq hn (by rw [hbeq]) (fun v ↦ (t v).2) w u ch hlt_wu
                (by rw [hbeq]) rfl info (X ch w) (X ch u) (σ ch w) (σ ch u)).trans hbf
            simp [hbf']
      · intro hall
        constructor
        · intro y hy
          unfold computeSubcubeRejections at hy
          rw [machineTriple_subcubeMachine hn] at hy
          by_cases hxy : blockOf hn u ≤ y
          · simp only [ite_eq_left hxy, ite_true, decide_eq_true_eq] at hy
            rcases hy with ⟨w, hw, hbody⟩
            by_cases hlt : canonLt hn u w
            · rw [dite_eq_left hlt, dite_eq_left (by rw [hw])] at hbody
              dsimp only [adjDist, xσ1Dist, xσ2Dist] at hbody
              rw [twoHopDistribute_correct hn (fun xyz ↦ xyz.1) (fun xyz ↦ xyz.2.1) edgeInfo
                  (blockOf hn u) y (blockOf hn ch) u w rfl hw,
                twoHopDistribute_correct hn (fun xyz ↦ xyz.1) (fun xyz ↦ xyz.2.2)
                  (fun v ch' ↦ (X ch' v, σ ch' v))
                  (blockOf hn u) y (blockOf hn ch) u ch rfl rfl,
                twoHopDistribute_correct hn (fun xyz ↦ xyz.2.1) (fun xyz ↦ xyz.2.2)
                  (fun v ch' ↦ (X ch' v, σ ch' v))
                  (blockOf hn u) y (blockOf hn ch) w ch hw rfl] at hbody
              cases hinfo : edgeInfo u w with
              | none => simp [hinfo] at hbody
              | some info =>
                rw [hinfo] at hbody
                have huw : G.Adj u w := (hE.isSome_iff u w).mp (by simp [hinfo])
                have hacc := hall w huw
                rw [hedgeAcc_canon ch u w huw hlt info hinfo] at hacc
                subst hw
                simp [hacc] at hbody
            · rw [dite_eq_right hlt] at hbody
              by_cases hlt' : canonLt hn w u
              · have hyeq : y = blockOf hn u :=
                  le_antisymm (hw ▸ blockOf_le_of_canonLt hn hlt') hxy
                subst hyeq
                rw [dite_eq_left hlt', dite_eq_left (by rw [hw])] at hbody
                dsimp only [adjDist, xσ1Dist, xσ2Dist] at hbody
                rw [twoHopDistribute_correct hn (fun xyz ↦ xyz.1) (fun xyz ↦ xyz.2.1) edgeInfo
                    (blockOf hn u) (blockOf hn u) (blockOf hn ch) w u hw rfl,
                  twoHopDistribute_correct hn (fun xyz ↦ xyz.1) (fun xyz ↦ xyz.2.2)
                    (fun v ch' ↦ (X ch' v, σ ch' v))
                    (blockOf hn u) (blockOf hn u) (blockOf hn ch) w ch hw rfl,
                  twoHopDistribute_correct hn (fun xyz ↦ xyz.2.1) (fun xyz ↦ xyz.2.2)
                    (fun v ch' ↦ (X ch' v, σ ch' v))
                    (blockOf hn u) (blockOf hn u) (blockOf hn ch) u ch rfl rfl] at hbody
                cases hinfo : edgeInfo w u with
                | none => simp [hinfo] at hbody
                | some info =>
                  rw [hinfo] at hbody
                  have hwu : G.Adj w u := (hE.isSome_iff w u).mp (by simp [hinfo])
                  have hacc := hall w hwu.symm
                  have hsym : edgeAcc ch
                      ⟨s(u, w), G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hwu.symm)⟩ =
                      edgeAcc ch ⟨s(w, u), G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hwu)⟩ := by
                    congr 1; exact Subtype.ext Sym2.eq_swap
                  rw [hsym, hedgeAcc_canon ch w u hwu hlt' info hinfo] at hacc
                  have hacc' : readSubcubeCoin hn
                      (t (subcubeMachine (blockOf hn u) (blockOf hn u) (blockOf hn ch))).2 w u ch
                      hlt' (by rw [hw]) info (X ch w) (X ch u) (σ ch w) (σ ch u) = true :=
                    (readSubcubeCoin_eq_of_eq hn (by rw [hw]) (fun v ↦ (t v).2) w u ch hlt'
                      (by rw [hw]) rfl info (X ch w) (X ch u) (σ ch w) (σ ch u)).trans hacc
                  simp [hacc'] at hbody
              · rw [dite_eq_right hlt'] at hbody
                simp at hbody
          · simp [ite_eq_right hxy] at hy
        · intro x hx
          unfold computeSubcubeRejections at hx
          rw [machineTriple_subcubeMachine hn] at hx
          by_cases hxy : x ≤ blockOf hn u
          · by_cases hlt_xy : x < blockOf hn u
            · simp only [ite_eq_left hxy, dite_eq_left hlt_xy, dite_true, ite_true,
                decide_eq_true_eq] at hx
              rcases hx with ⟨w, hw, hbody⟩
              rw [dite_eq_left (by rw [hw])] at hbody
              dsimp only [adjDist, xσ1Dist, xσ2Dist] at hbody
              rw [twoHopDistribute_correct hn (fun xyz ↦ xyz.1) (fun xyz ↦ xyz.2.1) edgeInfo
                  x (blockOf hn u) (blockOf hn ch) w u hw rfl,
                twoHopDistribute_correct hn (fun xyz ↦ xyz.1) (fun xyz ↦ xyz.2.2)
                  (fun v ch' ↦ (X ch' v, σ ch' v))
                  x (blockOf hn u) (blockOf hn ch) w ch hw rfl,
                twoHopDistribute_correct hn (fun xyz ↦ xyz.2.1) (fun xyz ↦ xyz.2.2)
                  (fun v ch' ↦ (X ch' v, σ ch' v))
                  x (blockOf hn u) (blockOf hn ch) u ch rfl rfl] at hbody
              cases hinfo : edgeInfo w u with
              | none => simp [hinfo] at hbody
              | some info =>
                rw [hinfo] at hbody
                have hwu : G.Adj w u := (hE.isSome_iff w u).mp (by simp [hinfo])
                have hacc := hall w hwu.symm
                have hsym : edgeAcc ch
                    ⟨s(u, w), G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hwu.symm)⟩ =
                    edgeAcc ch ⟨s(w, u), G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hwu)⟩ := by
                  congr 1; exact Subtype.ext Sym2.eq_swap
                have hlt' : canonLt hn w u := Or.inl (hw.symm ▸ hlt_xy)
                rw [hsym, hedgeAcc_canon ch w u hwu hlt' info hinfo] at hacc
                subst hw
                simp [hacc] at hbody
            · simp [ite_eq_left hxy, dite_eq_right hlt_xy] at hx
          · simp [ite_eq_right hxy] at hx
    by_cases hcond : ∀ w : Fin n, (hw : G.Adj u w) →
        edgeAcc ch ⟨s(u, w), G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hw)⟩ = true
    · rw [ite_eq_left hcond, hiff.mpr hcond]; simp
    · rw [ite_eq_right hcond, Bool.eq_false_iff.mpr (fun h ↦ hcond (hiff.mp h))]; simp

/-- **Exact distributional correctness of Theorem 1 (`simulateNChainsStep_runPMF`)**:
running `simulateNChainsStep hn spec` on any graph `G`, valid symmetric annotations
`(edgeInfo, vInfo)`, and `n` initial labelings `X : Fin n → Fin n → 𝒜` produces the EXACT
product distribution of one transition of the `n` independent Distributed Metropolis-Hastings
chains `(distributedMH (spec.toPairwiseMRF edgeInfo hE vInfo ch) _ _).step (X ch)`. -/
theorem simulateNChainsStep_runPMF {n : ℕ} (hn : 1 ≤ n)
    {EInfo VInfo 𝒜 : Type} [Fintype EInfo] [Fintype VInfo] [Fintype 𝒜] [Inhabited 𝒜]
    (spec : LocalMRFSpec n EInfo VInfo 𝒜)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (edgeInfo : Fin n → Fin n → Option EInfo) (hE : ValidEdgeInfo G edgeInfo)
    (vInfo : Fin n → VInfo) (X : Fin n → Fin n → 𝒜) :
    (simulateNChainsStep hn spec).runPMF (fun v ↦ (edgeInfo v, vInfo v, fun ch ↦ X ch v)) =
      (pi fun ch : Fin n ↦
        (distributedMH (spec.toPairwiseMRF edgeInfo hE vInfo ch)
          (spec.toPairwiseMRF_vertexWeight_pos edgeInfo hE vInfo ch)
          (spec.actProb ch)).step (X ch)).map
        (fun X' v ↦ (edgeInfo v, vInfo v, fun ch ↦ X' ch v)) := by
  classical
  let _ := fun v ↦ instFiniteSubcubeCoinKey hn EInfo 𝒜 v
  let _ := fun v ↦ Fintype.ofFinite (SubcubeCoinKey hn EInfo 𝒜 v)
  -- Express the `n`-chain product transition as `(pi qProp).bind (fun σ ↦ (pi edgeCoins).map ...)`.
  let F := fun ch ↦ spec.toPairwiseMRF edgeInfo hE vInfo ch
  let hb := fun ch ↦ spec.toPairwiseMRF_vertexWeight_pos edgeInfo hE vInfo ch
  let qProp (ch v : Fin n) : PMF (Option 𝒜) := optProposalPMF (F ch) (hb ch) (spec.actProb ch) v
  let edgeCoinPMF (σ : Fin n → Fin n → Option 𝒜) (ch : Fin n)
      (e : {e : Sym2 (Fin n) // e ∈ G.edgeFinset}) : PMF Bool :=
    coinPMF ((F ch).edgeAcceptProbSym2 (X ch) (σ ch) e.1)
  have hRHS :
      (pi fun ch : Fin n ↦ (distributedMH (F ch) (hb ch) (spec.actProb ch)).step (X ch)) =
        (pi fun ch ↦ pi (qProp ch)).bind fun σ ↦
          (pi fun ch ↦ pi (edgeCoinPMF σ ch)).map fun acc ch ↦
            applyMHUpdate G (X ch) (σ ch) (acc ch) := by
    have hstep : (fun ch ↦ (distributedMH (F ch) (hb ch) (spec.actProb ch)).step (X ch)) =
        fun ch ↦ (pi (qProp ch)).bind fun σc ↦
          (pi fun e : {e : Sym2 (Fin n) // e ∈ G.edgeFinset} ↦
            coinPMF ((F ch).edgeAcceptProbSym2 (X ch) σc e.1)).map (applyMHUpdate G (X ch) σc) := by
      funext ch; exact distributedMH_step (F ch) (hb ch) (spec.actProb ch) (X ch)
    rw [hstep, pi_bind]
    congr 1; funext σ
    rw [pi_map]
  rw [hRHS, PMF.map_bind]
  -- Split `RandV v = PropTape × CoinTape v` in `(simulateNChainsStep hn spec).runPMF`.
  let PropTape := (Fin n → Option EInfo) → VInfo → Fin n → Option 𝒜
  let propPMF (v : Fin n) : PMF PropTape :=
    pi fun adj ↦ pi fun vi ↦ pi fun ch ↦ spec.localOptProposalPMF ch v adj vi
  let coinPMF' (v : Fin n) : PMF (SubcubeCoinKey hn EInfo 𝒜 v → Bool) :=
    pi fun k ↦ coinPMF (subcubeCoinProb hn spec v k)
  let extractEdgeAcc (σ : Fin n → Fin n → Option 𝒜)
      (coins : ∀ v, SubcubeCoinKey hn EInfo 𝒜 v → Bool) (ch : Fin n)
      (e : {e : Sym2 (Fin n) // e ∈ G.edgeFinset}) : Bool :=
    let u := (canonPair hn G e).1
    let w := (canonPair hn G e).2
    let hlt : canonLt hn u w := canonPair_lt hn G e
    let M := subcubeMachine (blockOf hn u) (blockOf hn w) (blockOf hn ch)
    let hadj : G.Adj u w := G.mem_edgeSet.mp (canonPair_mk hn G e ▸ G.mem_edgeFinset.mp e.2)
    let hsome : (edgeInfo u w).isSome := (hE.isSome_iff u w).mpr hadj
    let info := (edgeInfo u w).get hsome
    readSubcubeCoin hn (coins M) u w ch hlt rfl info (X ch u) (X ch w) (σ ch u) (σ ch w)
  -- Project `pi propPMF` to `σ : Fin n → Fin n → Option 𝒜`.
  have hprop_proj :
      (pi propPMF).map (fun pt ch v ↦ pt v (edgeInfo v) (vInfo v) ch) =
        pi fun ch ↦ pi (qProp ch) := by
    have hstep1 :
        (pi propPMF).map (fun pt v ch ↦ pt v (edgeInfo v) (vInfo v) ch) =
          pi fun v ↦ pi fun ch ↦ qProp ch v := by
      refine (pi_map propPMF (fun v (f : PropTape) ch ↦ f (edgeInfo v) (vInfo v) ch)).symm.trans ?_
      congr 1; funext v
      have hcoord1 : (propPMF v).map (fun f ↦ f (edgeInfo v)) =
          pi fun vi ↦ pi fun ch ↦ spec.localOptProposalPMF ch v (edgeInfo v) vi := by
        let f1 : Unit → (Fin n → Option EInfo) := fun _ ↦ edgeInfo v
        have h1 := pi_map_comp_inj (fun adj ↦ pi fun vi ↦ pi fun ch ↦
          spec.localOptProposalPMF ch v adj vi) f1 (fun _ _ _ ↦ rfl)
        have heq := congrArg (PMF.map fun g ↦ g ()) h1
        rw [PMF.map_comp] at heq
        refine heq.trans ?_
        ext x
        rw [PMF.map_apply, tsum_fintype]
        rw [Finset.sum_eq_single (fun _ ↦ x)]
        · simp [pi_apply, f1]
        · intro g _ hne
          have hneq : x ≠ g () := fun h ↦ hne (funext fun _ ↦ h.symm)
          simp [hneq]
        · intro hn'; exact absurd (Finset.mem_univ _) hn'
      have hcoord2 :
          (pi fun vi ↦ pi fun ch ↦ spec.localOptProposalPMF ch v (edgeInfo v) vi).map
            (fun f ↦ f (vInfo v)) =
          pi fun ch ↦ qProp ch v := by
        let f2 : Unit → VInfo := fun _ ↦ vInfo v
        have h2 := pi_map_comp_inj (fun vi ↦ pi fun ch ↦
          spec.localOptProposalPMF ch v (edgeInfo v) vi) f2 (fun _ _ _ ↦ rfl)
        have heq := congrArg (PMF.map fun g ↦ g ()) h2
        rw [PMF.map_comp] at heq
        refine heq.trans ?_
        ext x
        rw [PMF.map_apply, tsum_fintype]
        rw [Finset.sum_eq_single (fun _ ↦ x)]
        · simp only [ite_true, pi_apply, Fintype.prod_unique, f2, qProp, F]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [spec.localOptProposalPMF_eq_optProposalPMF hE vInfo i v]
        · intro g _ hne
          have hneq : x ≠ g () := fun h ↦ hne (funext fun _ ↦ h.symm)
          simp [hneq]
        · intro hn'; exact absurd (Finset.mem_univ _) hn'
      calc
        (propPMF v).map (fun f ch ↦ f (edgeInfo v) (vInfo v) ch)
          = ((propPMF v).map (fun f ↦ f (edgeInfo v))).map (fun f ↦ f (vInfo v)) := by
              rw [PMF.map_comp]; rfl
        _ = pi fun ch ↦ qProp ch v := by rw [hcoord1, hcoord2]
    calc
      (pi propPMF).map (fun pt ch v ↦ pt v (edgeInfo v) (vInfo v) ch)
        = ((pi propPMF).map (fun pt v ch ↦ pt v (edgeInfo v) (vInfo v) ch)).map
            (fun f ch v ↦ f v ch) := by rw [PMF.map_comp]; rfl
      _ = (pi fun v ↦ pi fun ch ↦ qProp ch v).map (fun f ch v ↦ f v ch) := by rw [hstep1]
      _ = pi fun ch ↦ pi (qProp ch) := pi_map_transpose (fun v ch ↦ qProp ch v)
  -- Project `pi coinPMF'` to `edgeAcc` for any fixed `σ`.
  have hcoin_proj : ∀ σ : Fin n → Fin n → Option 𝒜,
      (pi coinPMF').map (extractEdgeAcc σ) = pi fun ch ↦ pi (edgeCoinPMF σ ch) := by
    intro σ
    let J := Σ v : Fin n, SubcubeCoinKey hn EInfo 𝒜 v
    let I := Fin n × {e : Sym2 (Fin n) // e ∈ G.edgeFinset}
    let idxMap (che : I) : J :=
      let ch := che.1
      let e := che.2
      let u := (canonPair hn G e).1
      let w := (canonPair hn G e).2
      let hlt : canonLt hn u w := canonPair_lt hn G e
      let M := subcubeMachine (blockOf hn u) (blockOf hn w) (blockOf hn ch)
      let hadj : G.Adj u w := G.mem_edgeSet.mp (canonPair_mk hn G e ▸ G.mem_edgeFinset.mp e.2)
      let hsome : (edgeInfo u w).isSome := (hE.isSome_iff u w).mpr hadj
      let info := (edgeInfo u w).get hsome
      ⟨M, mkSubcubeCoinKey hn u w ch hlt rfl info (X ch u) (X ch w) (σ ch u) (σ ch w)⟩
    have hidx_inj : Function.Injective idxMap := by
      intro ⟨ch₁, e₁⟩ ⟨ch₂, e₂⟩ heq
      have htr := congrArg (fun j : J ↦ subcubeCoinKeyTriple hn j.1 j.2) heq
      dsimp only [idxMap] at htr
      rw [subcubeCoinKeyTriple_mk, subcubeCoinKeyTriple_mk] at htr
      have hu : (canonPair hn G e₁).1 = (canonPair hn G e₂).1 := congrArg (fun t ↦ t.1) htr
      have hw : (canonPair hn G e₁).2 = (canonPair hn G e₂).2 := congrArg (fun t ↦ t.2.1) htr
      have hch : ch₁ = ch₂ := congrArg (fun t ↦ t.2.2) htr
      have he_eq : e₁ = e₂ := Subtype.ext (by
        rw [← canonPair_mk hn G e₁, ← canonPair_mk hn G e₂, hu, hw])
      exact Prod.ext hch he_eq
    have hprob_eq : ∀ che : I,
        coinPMF (subcubeCoinProb hn spec (idxMap che).1 (idxMap che).2) =
          edgeCoinPMF σ che.1 che.2 := by
      rintro ⟨ch, e⟩
      dsimp only [idxMap, edgeCoinPMF]
      rw [subcubeCoinProb_mk]
      congr 1
      have hadj : G.Adj (canonPair hn G e).1 (canonPair hn G e).2 :=
        G.mem_edgeSet.mp (canonPair_mk hn G e ▸ G.mem_edgeFinset.mp e.2)
      have hsome : (edgeInfo (canonPair hn G e).1 (canonPair hn G e).2).isSome :=
        (hE.isSome_iff _ _).mpr hadj
      have hinfo : edgeInfo (canonPair hn G e).1 (canonPair hn G e).2 =
          some ((edgeInfo (canonPair hn G e).1 (canonPair hn G e).2).get hsome) :=
        (Option.some_get hsome).symm
      have he_eq : (F ch).edgeAcceptProbSym2 (X ch) (σ ch) e.1 =
          (F ch).edgeAcceptProbSym2 (X ch) (σ ch) s((canonPair hn G e).1, (canonPair hn G e).2) :=
        congrArg _ (canonPair_mk hn G e).symm
      rw [he_eq, PairwiseMRF.edgeAcceptProbSym2_mk,
        spec.edgeAcceptProb_toPairwiseMRF hE vInfo ch _ _ hinfo]
    -- Combine `pi_map_sigma_clean`, `pi_map_comp_inj`, and uncurrying `I = Fin n × Edge`.
    have hflat : (pi coinPMF').map (fun coins che ↦ extractEdgeAcc σ coins che.1 che.2) =
        pi (fun che : I ↦ edgeCoinPMF σ che.1 che.2) := by
      have h1 : (pi coinPMF').map (fun coins (j : J) ↦ coins j.1 j.2) =
          pi (fun j : J ↦ coinPMF (subcubeCoinProb hn spec j.1 j.2)) :=
        pi_map_sigma_clean (fun v k ↦ coinPMF (subcubeCoinProb hn spec v k))
      have h2 := pi_map_comp_inj (fun j : J ↦ coinPMF (subcubeCoinProb hn spec j.1 j.2))
        idxMap hidx_inj
      calc
        (pi coinPMF').map (fun coins che ↦ extractEdgeAcc σ coins che.1 che.2)
          = ((pi coinPMF').map (fun coins (j : J) ↦ coins j.1 j.2)).map
              (fun flat che ↦ flat (idxMap che)) := by
              rw [PMF.map_comp]; rfl
        _ = (pi fun j : J ↦ coinPMF (subcubeCoinProb hn spec j.1 j.2)).map
              (fun flat che ↦ flat (idxMap che)) := by rw [h1]
        _ = pi fun che : I ↦ coinPMF (subcubeCoinProb hn spec (idxMap che).1 (idxMap che).2) := h2
        _ = pi fun che : I ↦ edgeCoinPMF σ che.1 che.2 := by
            congr 1; funext che; exact hprob_eq che
    have huncurry :
        (pi fun che : I ↦ edgeCoinPMF σ che.1 che.2).map (fun f ch e ↦ f (ch, e)) =
          pi fun ch ↦ pi (edgeCoinPMF σ ch) := by
      let Gmap : (I → Bool) → Fin n → {e : Sym2 (Fin n) // e ∈ G.edgeFinset} → Bool :=
        fun f ch e ↦ f (ch, e)
      have hinj : Function.Injective Gmap := fun f₁ f₂ heq ↦ by
        funext ⟨ch, e⟩; exact congrFun (congrFun heq ch) e
      ext h
      have hpre : Gmap (fun che ↦ h che.1 che.2) = h := rfl
      have hmap := pmf_map_apply_inj (pi fun che : I ↦ edgeCoinPMF σ che.1 che.2) hinj
        (fun che ↦ h che.1 che.2)
      rw [hpre] at hmap
      change ((pi fun che : I ↦ edgeCoinPMF σ che.1 che.2).map Gmap) h = _
      rw [hmap, pi_apply, pi_apply]
      simp_rw [pi_apply]
      exact Fintype.prod_prod_type _
    calc
      (pi coinPMF').map (extractEdgeAcc σ)
        = ((pi coinPMF').map (fun coins che ↦ extractEdgeAcc σ coins che.1 che.2)).map
            (fun f ch e ↦ f (ch, e)) := by rw [PMF.map_comp]; rfl
      _ = pi fun ch ↦ pi (edgeCoinPMF σ ch) := by rw [hflat, huncurry]
  -- Assemble the full runPMF equality.
  rw [RandCCProtocol.runPMF_eq]
  have hpi_rand :
      (pi fun v ↦ (propPMF v).bind fun pt ↦ (coinPMF' v).map (pt, ·)) =
        (pi propPMF).bind fun pt ↦ (pi coinPMF').map fun cs v ↦ (pt v, cs v) := by
    rw [pi_bind]
    congr 1; funext pt
    rw [pi_map]
  change ((pi fun v ↦ (propPMF v).bind fun pt ↦ (coinPMF' v).map (pt, ·)).map
    (fun (t : ∀ v, PropTape × (SubcubeCoinKey hn EInfo 𝒜 v → Bool)) ↦
      (simulateNChainsStep hn spec).protocol.run
        (fun v ↦ ((edgeInfo v, vInfo v, fun ch ↦ X ch v), t v)))) = _
  rw [hpi_rand, PMF.map_bind]
  -- Replace the deterministic run using `simulateNChainsStep_det_eq`.
  have hinner : ∀ pt : Fin n → PropTape,
      ((pi coinPMF').map fun cs v ↦ (pt v, cs v)).map
          (fun t ↦ (simulateNChainsStep hn spec).protocol.run
            (fun v ↦ ((edgeInfo v, vInfo v, fun ch ↦ X ch v), t v))) =
        ((pi fun ch ↦ pi (edgeCoinPMF (fun ch v ↦ pt v (edgeInfo v) (vInfo v) ch) ch)).map
          fun acc ch ↦ applyMHUpdate G (X ch) (fun v ↦ pt v (edgeInfo v) (vInfo v) ch) (acc ch)).map
          (fun X' v ↦ (edgeInfo v, vInfo v, fun ch ↦ X' ch v)) := by
    intro pt
    set σpt : Fin n → Fin n → Option 𝒜 := fun ch v ↦ pt v (edgeInfo v) (vInfo v) ch
    calc
      ((pi coinPMF').map fun cs v ↦ (pt v, cs v)).map
          (fun t ↦ (simulateNChainsStep hn spec).protocol.run
            (fun v ↦ ((edgeInfo v, vInfo v, fun ch ↦ X ch v), t v)))
        = (pi coinPMF').map (fun cs v ↦ (edgeInfo v, vInfo v,
            fun ch ↦ applyMHUpdate G (X ch) (σpt ch) (extractEdgeAcc σpt cs ch) v)) := by
            rw [PMF.map_comp]
            congr 1; funext cs
            exact simulateNChainsStep_det_eq hn spec G edgeInfo hE vInfo X (fun v ↦ (pt v, cs v))
      _ = ((pi coinPMF').map (extractEdgeAcc σpt)).map (fun acc v ↦
            (edgeInfo v, vInfo v, fun ch ↦ applyMHUpdate G (X ch) (σpt ch) (acc ch) v)) := by
            rw [PMF.map_comp]; rfl
      _ = (pi fun ch ↦ pi (edgeCoinPMF σpt ch)).map (fun acc v ↦
            (edgeInfo v, vInfo v, fun ch ↦ applyMHUpdate G (X ch) (σpt ch) (acc ch) v)) := by
            rw [hcoin_proj σpt]
      _ = _ := by rw [PMF.map_comp]; rfl
  simp_rw [hinner]
  rw [← hprop_proj, PMF.bind_map]
  rfl

/-- Iterating `simulateNChainsStep hn spec` for `t` steps produces the exact product of `t`-step
Markov chain distributions in `t * (40 + 320 * ⌊n^{1/3}⌋)` synchronous rounds. -/
theorem simulateNChainsSteps_runPMF {n : ℕ} (hn : 1 ≤ n)
    {EInfo VInfo 𝒜 : Type} [Fintype EInfo] [Fintype VInfo] [Fintype 𝒜] [Inhabited 𝒜]
    (spec : LocalMRFSpec n EInfo VInfo 𝒜)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (edgeInfo : Fin n → Fin n → Option EInfo) (hE : ValidEdgeInfo G edgeInfo)
    (vInfo : Fin n → VInfo) (X : Fin n → Fin n → 𝒜) (t : ℕ) :
    let _ : Inhabited (SimMsg EInfo 𝒜) := ⟨Sum.inl none⟩
    ((simulateNChainsStep hn spec).iterate t).runPMF
        (fun v ↦ (edgeInfo v, vInfo v, fun ch ↦ X ch v)) =
      (pi fun ch : Fin n ↦
        ((distributedMH (spec.toPairwiseMRF edgeInfo hE vInfo ch)
          (spec.toPairwiseMRF_vertexWeight_pos edgeInfo hE vInfo ch)
          (spec.actProb ch)) ^ t) (X ch)).map
        (fun X' v ↦ (edgeInfo v, vInfo v, fun ch ↦ X' ch v)) := by
  dsimp only
  let _ : Inhabited (SimMsg EInfo 𝒜) := ⟨Sum.inl none⟩
  induction t generalizing X with
  | zero =>
    rw [RandCCProtocol.runPMF_iterate_zero]
    have hpi : (pi fun ch : Fin n ↦
        ((distributedMH (spec.toPairwiseMRF edgeInfo hE vInfo ch)
          (spec.toPairwiseMRF_vertexWeight_pos edgeInfo hE vInfo ch)
          (spec.actProb ch)) ^ 0) (X ch)) = PMF.pure X := by
      ext Y
      rw [pi_apply, PMF.pure_apply]
      by_cases hYX : Y = X
      · subst hYX
        simp [pow_zero, Cslib.Probability.MarkovChain.one_apply]
      · have hex : ∃ ch : Fin n, Y ch ≠ X ch := by
          by_contra hall; push Not at hall; exact hYX (funext hall)
        rcases hex with ⟨ch, hne⟩
        rw [ite_eq_right hYX]
        exact Finset.prod_eq_zero (Finset.mem_univ ch) (by
          simp [pow_zero, Cslib.Probability.MarkovChain.one_apply, hne])
    rw [hpi, PMF.pure_map]
  | succ t ih =>
    rw [RandCCProtocol.runPMF_iterate_succ, ih X, PMF.bind_map]
    have hstep : ∀ Y : Fin n → Fin n → 𝒜,
        (simulateNChainsStep hn spec).runPMF (fun v ↦ (edgeInfo v, vInfo v, fun ch ↦ Y ch v)) =
          (pi fun ch : Fin n ↦
            (distributedMH (spec.toPairwiseMRF edgeInfo hE vInfo ch)
              (spec.toPairwiseMRF_vertexWeight_pos edgeInfo hE vInfo ch)
              (spec.actProb ch)).step (Y ch)).map
            (fun X' v ↦ (edgeInfo v, vInfo v, fun ch ↦ X' ch v)) :=
      fun Y ↦ simulateNChainsStep_runPMF hn spec G edgeInfo hE vInfo Y
    simp_rw [Function.comp_def, hstep, ← PMF.map_bind]
    congr 1
    rw [← pi_bind]
    refine congrArg pi (funext fun ch ↦ ?_)
    exact (Cslib.Probability.MarkovChain.pow_succ_apply _ t (X ch)).symm

/-- **Theorem 1 (`simulationTheorem`, Section 1.1 line 80 & Section 3.2 line 233)**:
For any `n ≥ 1` and any local pairwise MRF family `spec` for `n` chains, there exists a
randomized Congested Clique protocol with message alphabet `SimMsg EInfo 𝒜` running in at most
`40 + 320 * n^{1/3}` synchronous rounds that simulates one exact transition of all `n` independent
Distributed Metropolis-Hastings chains in parallel. -/
theorem simulationTheorem {n : ℕ} (hn : 1 ≤ n)
    {EInfo VInfo 𝒜 : Type} [Finite EInfo] [Finite VInfo] [Fintype 𝒜] [Inhabited 𝒜]
    (spec : LocalMRFSpec n EInfo VInfo 𝒜) :
    ∃ P : RandCCProtocol.{0, 0, 0, 0, 0} n (fun _ ↦ SimInput n EInfo VInfo 𝒜)
      (SimMsg EInfo 𝒜) (fun _ ↦ SimInput n EInfo VInfo 𝒜),
      (P.rounds : ℝ) ≤ 40 + 320 * (n : ℝ) ^ ((1 : ℝ) / 3) ∧
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
        (edgeInfo : Fin n → Fin n → Option EInfo) (hE : ValidEdgeInfo G edgeInfo)
        (vInfo : Fin n → VInfo) (X : Fin n → Fin n → 𝒜),
        P.runPMF (fun v ↦ (edgeInfo v, vInfo v, fun ch ↦ X ch v)) =
          (pi fun ch : Fin n ↦
            (distributedMH (spec.toPairwiseMRF edgeInfo hE vInfo ch)
              (spec.toPairwiseMRF_vertexWeight_pos edgeInfo hE vInfo ch)
              (spec.actProb ch)).step (X ch)).map
            (fun X' v ↦ (edgeInfo v, vInfo v, fun ch ↦ X' ch v)) := by
  let _ := Fintype.ofFinite EInfo
  let _ := Fintype.ofFinite VInfo
  exact ⟨simulateNChainsStep hn spec, simulateNChainsStep_rounds_le hn spec,
    fun G _ edgeInfo hE vInfo X ↦ simulateNChainsStep_runPMF hn spec G edgeInfo hE vInfo X⟩

end SimConstruction

end Papers.arxiv_2508_13083
