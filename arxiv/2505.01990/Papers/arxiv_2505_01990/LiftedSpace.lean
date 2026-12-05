module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ansh Nagda, Prasad Raghavendra, "On optimal
   distinguishers for Planted Clique", arXiv:2505.01990, https://arxiv.org/abs/2505.01990.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_01990.VertexResampling
public import Papers.arxiv_2505_01990.Hypercontractivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lifted Planted Clique Space and Orthogonal Subspace Decomposition

Formalizes the lifted product space $\Psi = \mathrm{Ber}(q)^{\otimes n} \times G(n, 1/2)$,
the lifted Markov chain $M^*$, distributional equivalence (`obs:equiv`, `anti.tex:31-46`), and
the orthogonal decomposition into valid-pair subspaces $W_{A, B}$ (`fact:sub-orth`,
`anti.tex:48-56`) of Ansh Nagda and Prasad Raghavendra, *On optimal distinguishers for Planted
Clique* (`arXiv:2505.01990`), unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `liftedPsi`, `liftedChainNoPerm`, `liftedPermuteChain`, `liftedChain`, `liftFn`.
* `liftedChar`, `liftedCoeff`, `IsValidPair`, `WSubspace`, `WGraded`, `WLeq`, `WGt`,
  `projWLeq`, `projWGt`.

## Main results

* `obs_equiv_planted`, `obs_equiv_noiseOp`: `obs:equiv` (`anti.tex:44-46`).
* `fact_sub_orth_orthogonal`, `fact_sub_orth_span`: `fact:sub-orth` (`anti.tex:54-56`).
-/

public section

namespace Papers.arxiv_2505_01990

open Finset Cslib.Probability Cslib.BitString
open scoped BigOperators ENNReal Cslib.Probability.PMF


/-! ### Lifted Space, Distributions, Markov Chains, and `obs:equiv` -/

section LiftedSpace

/-- Lifted product distribution $\Psi = \mathrm{Ber}(q)^{\otimes n} \times G(n, 1/2)$
(`anti.tex:31-32`). -/
@[expose] noncomputable def liftedPsi (n : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    PMF ((Fin n → Bool) × GraphBits n) :=
  (bernoulliPi n q hq0 hq1).bind fun x ↦ (erdosRenyi n).map (x, ·)

/-- Expectation under `liftedPsi` splits into iterated expectations over $x$ and $G$. -/
theorem expectPMF_liftedPsi {n : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (g : (Fin n → Bool) × GraphBits n → ℝ) :
    expectPMF (liftedPsi n q hq0 hq1) g =
      expectPMF (bernoulliPi n q hq0 hq1) (fun x ↦ expectPMF (erdosRenyi n) (fun G ↦ g (x,
        G))) := by
  rw [liftedPsi, expectPMF_bind]
  refine sum_congr rfl fun x _ ↦ ?_
  dsimp only
  rw [expectPMF_map]

/-- Product expectation identity under `liftedPsi`. -/
theorem expectPMF_liftedPsi_mul {n : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (a : (Fin n → Bool) → ℝ) (b : GraphBits n → ℝ) :
    expectPMF (liftedPsi n q hq0 hq1) (fun p ↦ a p.1 * b p.2) =
      expectPMF (bernoulliPi n q hq0 hq1) a * expectPMF (erdosRenyi n) b := by
  rw [expectPMF_liftedPsi]
  have hinner (x : Fin n → Bool) :
      expectPMF (erdosRenyi n) (fun G ↦ a x * b G) = a x * expectPMF (erdosRenyi n) b :=
    expectPMF_const_mul _ _ _
  simp_rw [hinner, expectPMF_mul_const]

/-- Lift a graph function $f : \mathrm{GraphBits}\ n \to \mathbb{R}$ to $(x, G) \mapsto
f(G \vee \mathrm{clique}(x))$ (`anti.tex:45`). -/
@[expose] def liftFn {n : ℕ} (f : GraphBits n → ℝ) (p : (Fin n → Bool) × GraphBits n) : ℝ :=
  f (plantClique p.1 p.2)

/-- Simultaneous vertex permutation on lifted states $(x, G)$. -/
@[expose] def permuteLifted {n : ℕ} (π : Equiv.Perm (Fin n))
    (p : (Fin n → Bool) × GraphBits n) : (Fin n → Bool) × GraphBits n :=
  (fun i ↦ p.1 (π⁻¹ i), permuteGraph π p.2)

/-- Pair formula for `permuteLifted`. -/
theorem permuteLifted_eq_prod {n : ℕ} (π : Equiv.Perm (Fin n))
    (p : (Fin n → Bool) × GraphBits n) :
    permuteLifted π p = (fun i ↦ p.1 (π⁻¹ i), permuteGraph π p.2) :=
  rfl

/-- Equivalence induced by `permuteLifted π`. -/
@[expose] def permuteLiftedEquiv {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ((Fin n → Bool) × GraphBits n) ≃ ((Fin n → Bool) × GraphBits n) where
  toFun := permuteLifted π
  invFun := permuteLifted π⁻¹
  left_inv p := by
    apply Prod.ext
    · funext i; simp [permuteLifted]
    · exact (permuteGraphEquiv π).left_inv p.2
  right_inv p := by
    apply Prod.ext
    · funext i; simp [permuteLifted]
    · exact (permuteGraphEquiv π).right_inv p.2

/-- A function on lifted states $(x, G)$ is $S_n$-symmetric if it is invariant under
simultaneous vertex permutations (`anti.tex:65`). -/
@[expose] def IsLiftedSymmetric {n : ℕ} (h : (Fin n → Bool) × GraphBits n → ℝ) : Prop :=
  ∀ (π : Equiv.Perm (Fin n)) (p : (Fin n → Bool) × GraphBits n), h (permuteLifted π p) = h p

/-- `plantClique` is equivariant under simultaneous vertex permutations. -/
theorem plantClique_permuteLifted {n : ℕ} (π : Equiv.Perm (Fin n))
    (x : Fin n → Bool) (G : GraphBits n) :
    plantClique (fun i ↦ x (π⁻¹ i)) (permuteGraph π G) = permuteGraph π (plantClique x G) := by
  funext e
  simp only [plantClique_eq_or, permuteGraph_eq_comp]
  congr 1
  rw [permuteEdge_eq_ite]
  split_ifs
  · rfl
  · exact Bool.and_comm _ _

/-- Unpermuted lifted vertex-resampling Markov chain $M^*_p$: given $(x, G)$, sample
$z \sim \mathrm{Ber}(p)^{\otimes n}$ and $R \sim G(n, 1/2)$, set $y = x \wedge z$, and keep
$G_e$ iff $z_u = z_v = 1$. -/
@[expose] noncomputable def liftedChainNoPerm (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    MarkovChain ((Fin n → Bool) × GraphBits n) where
  step xG :=
    (bernoulliPi n p hp0 hp1).bind fun z ↦
      (erdosRenyi n).map fun R ↦
        (fun i ↦ xG.1 i && z i, fun e ↦ if z e.1.1 && z e.1.2 then xG.2 e else R e)

/-- Lifted random vertex-permutation Markov chain. -/
@[expose] noncomputable def liftedPermuteChain (n : ℕ) :
    MarkovChain ((Fin n → Bool) × GraphBits n) where
  step xG := (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map fun π ↦ permuteLifted π xG

/-- Lifted permuted vertex-resampling Markov chain $M^*$ (`anti.tex:33-42`): first apply a
uniform vertex permutation, then run `liftedChainNoPerm`. -/
@[expose] noncomputable def liftedChain (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    MarkovChain ((Fin n → Bool) × GraphBits n) :=
  liftedPermuteChain n * liftedChainNoPerm n p hp0 hp1

/-- Product-chain characterization of `liftedChain`. -/
theorem liftedChain_eq_mul (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    liftedChain n p hp0 hp1 = liftedPermuteChain n * liftedChainNoPerm n p hp0 hp1 :=
  rfl

/-- Pushing `liftedPsi n q` forward through `plantClique` recovers `plantedClique n q`. -/
theorem map_liftedPsi_plantClique (n : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (liftedPsi n q hq0 hq1).map (fun p ↦ plantClique p.1 p.2) = plantedClique n q hq0 hq1 := by
  rw [liftedPsi, plantedClique_eq_bind, PMF.map_bind]
  refine congrArg ((bernoulliPi n q hq0 hq1).bind ·) (funext fun x ↦ ?_)
  exact PMF.map_comp _ _ _

/-- Pointwise coupling identity for `liftedChainNoPerm` and `vertexResample`. -/
theorem map_liftedChainNoPerm_plantClique (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (xG : (Fin n → Bool) × GraphBits n) :
    (liftedChainNoPerm n p hp0 hp1 xG).map (fun q ↦ plantClique q.1 q.2) =
      vertexResample n p hp0 hp1 (plantClique xG.1 xG.2) := by
  change ((bernoulliPi n p hp0 hp1).bind fun z ↦
      (erdosRenyi n).map fun R ↦
        (fun i ↦ xG.1 i && z i, fun e ↦ if z e.1.1 && z e.1.2 then xG.2 e else R e)).map
      (fun q ↦ plantClique q.1 q.2) = _
  rw [PMF.map_bind, vertexResample_step_eq]
  refine congrArg ((bernoulliPi n p hp0 hp1).bind ·) (funext fun z ↦ ?_)
  rw [PMF.map_comp]
  refine congrArg (fun φ ↦ (erdosRenyi n).map φ) (funext fun R ↦ funext fun e ↦ ?_)
  simp only [Function.comp_apply, plantClique_eq_or]
  cases hz1 : z e.1.1 <;> cases hz2 : z e.1.2 <;> simp

/-- Pointwise coupling identity for `liftedPermuteChain` and `permuteChain`. -/
theorem map_liftedPermuteChain_plantClique (n : ℕ) (xG : (Fin n → Bool) × GraphBits n) :
    (liftedPermuteChain n xG).map (fun q ↦ plantClique q.1 q.2) =
      permuteChain n (plantClique xG.1 xG.2) := by
  change ((PMF.uniformOfFintype (Equiv.Perm (Fin n))).map (fun π ↦ permuteLifted π xG)).map
    (fun q ↦ plantClique q.1 q.2) = _
  rw [PMF.map_comp, permuteChain_step_eq]
  refine congrArg (fun φ ↦ (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map φ) (funext fun π ↦ ?_)
  exact plantClique_permuteLifted π xG.1 xG.2

/-- Pointwise coupling identity for `liftedChain` and `permutedVertexResample` (`anti.tex:43`). -/
theorem map_liftedChain_plantClique (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (xG : (Fin n → Bool) × GraphBits n) :
    (liftedChain n p hp0 hp1 xG).map (fun q ↦ plantClique q.1 q.2) =
      permutedVertexResample n p hp0 hp1 (plantClique xG.1 xG.2) := by
  change ((liftedPermuteChain n xG).bind (liftedChainNoPerm n p hp0 hp1)).map
      (fun q ↦ plantClique q.1 q.2) =
    (permuteChain n (plantClique xG.1 xG.2)).bind (vertexResample n p hp0 hp1)
  rw [PMF.map_bind, ← map_liftedPermuteChain_plantClique n xG, PMF.bind_map]
  exact congrArg ((liftedPermuteChain n xG).bind ·)
    (funext (map_liftedChainNoPerm_plantClique n hp0 hp1))

/-- **First half of `obs:equiv` (`anti.tex:44-46`)**: $f(G(n, 1/2, q))$ and $g(\Psi)$ have
identical distributions as real-valued random variables for $g(y, H) =
  f(H \vee \mathrm{clique}(y))$. -/
theorem obs_equiv_planted (n : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (f : GraphBits n → ℝ) :
    (liftedPsi n q hq0 hq1).map (liftFn f) = (plantedClique n q hq0 hq1).map f := by
  rw [← map_liftedPsi_plantClique n hq0 hq1, PMF.map_comp]
  rfl

/-- Operator intertwining $T^* (f \circ \mathrm{plant}) = (T f) \circ \mathrm{plant}$. -/
theorem noiseOp_liftedChain_liftFn (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : GraphBits n → ℝ) :
    noiseOp (liftedChain n p hp0 hp1) (liftFn f) =
      liftFn (noiseOp (permutedVertexResample n p hp0 hp1) f) := by
  funext xG
  rw [noiseOp_eq_stepOp, MarkovChain.stepOp_apply, ← expectPMF_eq_sum, liftFn, noiseOp_eq_stepOp,
    MarkovChain.stepOp_apply,
    ← expectPMF_eq_sum, ← map_liftedChain_plantClique n hp0 hp1 xG, expectPMF_map]
  rfl

/-- **Second half of `obs:equiv` (`anti.tex:44-46`)**: $T f(G(n, 1/2, q))$ and
$T^* g(\Psi)$ have identical distributions as real-valued random variables. -/
theorem obs_equiv_noiseOp (n : ℕ) {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (f : GraphBits n → ℝ) :
    (liftedPsi n q hq0 hq1).map (noiseOp (liftedChain n p hp0 hp1) (liftFn f)) =
      (plantedClique n q hq0 hq1).map (noiseOp (permutedVertexResample n p hp0 hp1) f) := by
  rw [noiseOp_liftedChain_liftFn]
  exact obs_equiv_planted n hq0 hq1 (noiseOp (permutedVertexResample n p hp0 hp1) f)

/-- Expectation invariance under `liftFn`. -/
theorem expectPMF_liftedPsi_liftFn (n : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (f : GraphBits n → ℝ) :
    expectPMF (liftedPsi n q hq0 hq1) (liftFn f) = expectPMF (plantedClique n q hq0 hq1) f := by
  rw [← map_liftedPsi_plantClique n hq0 hq1, expectPMF_map]
  rfl

/-- $L^2$ norm invariance under `liftFn`. -/
theorem l2NormPMF_liftedPsi_liftFn (n : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (f : GraphBits n → ℝ) :
    l2NormPMF (liftedPsi n q hq0 hq1) (liftFn f) = l2NormPMF (plantedClique n q hq0 hq1) f := by
  rw [l2NormPMF_eq_sqrt, l2NormPMF_eq_sqrt]
  congr 1
  exact expectPMF_liftedPsi_liftFn n hq0 hq1 (fun G ↦ f G ^ 2)

/-- Anticoncentration invariance under `liftFn`. -/
theorem isAnticoncentrated_liftedPsi_liftFn_iff (n : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (f : GraphBits n → ℝ) (α θ : ℝ) :
    IsAnticoncentrated (liftedPsi n q hq0 hq1) (liftFn f) α θ ↔
      IsAnticoncentrated (plantedClique n q hq0 hq1) f α θ := by
  rw [isAnticoncentrated_iff, isAnticoncentrated_iff, l2NormPMF_liftedPsi_liftFn,
    ← expectPMF_indicator_one, ← expectPMF_indicator_one]
  have hEq : expectPMF (liftedPsi n q hq0 hq1)
        (fun x ↦ if x ∈ {p | θ * l2NormPMF (plantedClique n q hq0 hq1) f ≤ |liftFn f p|}
          then (1 : ℝ) else 0) =
      expectPMF (plantedClique n q hq0 hq1)
        (fun G ↦ if G ∈ {G | θ * l2NormPMF (plantedClique n q hq0 hq1) f ≤ |f G|}
          then (1 : ℝ) else 0) :=
    expectPMF_liftedPsi_liftFn n hq0 hq1
      (fun G ↦ if G ∈ {G | θ * l2NormPMF (plantedClique n q hq0 hq1) f ≤ |f G|} then 1 else 0)
  rw [hEq]

/-- Helper: `permuteLifted` composes as a group action. -/
theorem permuteLifted_comp {n : ℕ} (π₁ π₂ : Equiv.Perm (Fin n))
    (p : (Fin n → Bool) × GraphBits n) :
    permuteLifted π₁ (permuteLifted π₂ p) = permuteLifted (π₁ * π₂) p := by
  apply Prod.ext
  · funext i; simp [permuteLifted, mul_inv_rev]
  · funext e
    simp only [permuteLifted, permuteGraph_eq_comp]
    have hpair (σ : Equiv.Perm (Fin n)) (e₀ : Edge n) :
        ({(permuteEdge σ e₀).1.1, (permuteEdge σ e₀).1.2} : Finset (Fin n)) =
          {σ e₀.1.1, σ e₀.1.2} := by
      rw [permuteEdge_eq_ite]
      split_ifs
      · rfl
      · exact Finset.pair_comm _ _
    have heq_pair :
        ({(permuteEdge π₂⁻¹ (permuteEdge π₁⁻¹ e)).1.1,
          (permuteEdge π₂⁻¹ (permuteEdge π₁⁻¹ e)).1.2} : Finset (Fin n)) =
        {(permuteEdge (π₁ * π₂)⁻¹ e).1.1, (permuteEdge (π₁ * π₂)⁻¹ e).1.2} := by
      rw [hpair, hpair, mul_inv_rev]
      have h2 := hpair π₁⁻¹ e
      have hmem : ∀ v, (v = (permuteEdge π₁⁻¹ e).1.1 ∨ v = (permuteEdge π₁⁻¹ e).1.2) ↔
          (v = π₁⁻¹ e.1.1 ∨ v = π₁⁻¹ e.1.2) := by
        intro v
        have := Finset.ext_iff.mp h2 v
        simpa only [mem_insert, mem_singleton] using this
      ext u
      simp only [mem_insert, mem_singleton, Equiv.Perm.mul_apply]
      constructor
      · rintro (rfl | rfl)
        · rcases (hmem (permuteEdge π₁⁻¹ e).1.1).mp (Or.inl rfl) with he | he <;> simp [he]
        · rcases (hmem (permuteEdge π₁⁻¹ e).1.2).mp (Or.inr rfl) with he | he <;> simp [he]
      · rintro (rfl | rfl)
        · rcases (hmem (π₁⁻¹ e.1.1)).mpr (Or.inl rfl) with he | he <;> simp [← he]
        · rcases (hmem (π₁⁻¹ e.1.2)).mpr (Or.inr rfl) with he | he <;> simp [← he]
    apply congrArg p.2
    apply Subtype.ext
    have ha : (permuteEdge π₂⁻¹ (permuteEdge π₁⁻¹ e)).1.1 ∈
        ({(permuteEdge (π₁ * π₂)⁻¹ e).1.1, (permuteEdge (π₁ * π₂)⁻¹ e).1.2} : Finset (Fin n)) := by
      rw [← heq_pair]; simp
    have hb : (permuteEdge π₂⁻¹ (permuteEdge π₁⁻¹ e)).1.2 ∈
        ({(permuteEdge (π₁ * π₂)⁻¹ e).1.1, (permuteEdge (π₁ * π₂)⁻¹ e).1.2} : Finset (Fin n)) := by
      rw [← heq_pair]; simp
    rcases mem_insert.mp ha with h11 | h12
    · rcases mem_insert.mp hb with h21 | h22
      · exact False.elim ((permuteEdge π₂⁻¹ (permuteEdge π₁⁻¹ e)).2.ne (h11.trans h21.symm))
      · exact Prod.ext h11 (mem_singleton.mp h22)
    · rcases mem_insert.mp hb with h21 | h22
      · have h12' := mem_singleton.mp h12
        have hlt1 := (permuteEdge π₂⁻¹ (permuteEdge π₁⁻¹ e)).2
        have hlt2 := (permuteEdge (π₁ * π₂)⁻¹ e).2
        rw [h12', h21] at hlt1
        exact False.elim (lt_asymm hlt1 hlt2)
      · exact False.elim ((permuteEdge π₂⁻¹ (permuteEdge π₁⁻¹ e)).2.ne
          ((mem_singleton.mp h12).trans (mem_singleton.mp h22).symm))

/-- Every output of `noiseOp (liftedPermuteChain n)` is $S_n$-symmetric. -/
theorem isLiftedSymmetric_noiseOp_liftedPermuteChain (n : ℕ)
    (g : (Fin n → Bool) × GraphBits n → ℝ) :
    IsLiftedSymmetric (noiseOp (liftedPermuteChain n) g) := by
  intro σ xG
  rw [noiseOp_eq_stepOp, MarkovChain.stepOp_apply, MarkovChain.stepOp_apply, ← expectPMF_eq_sum,
    ← expectPMF_eq_sum]
  change expectPMF ((PMF.uniformOfFintype (Equiv.Perm (Fin n))).map
      (fun π ↦ permuteLifted π (permuteLifted σ xG))) g =
    expectPMF ((PMF.uniformOfFintype (Equiv.Perm (Fin n))).map (fun π ↦ permuteLifted π xG)) g
  rw [expectPMF_map, expectPMF_map]
  simp_rw [permuteLifted_comp, expectPMF_eq_sum, PMF.uniformOfFintype_apply]
  exact Equiv.sum_comp (Equiv.mulRight σ) fun π ↦
    ((Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞)⁻¹).toReal * g (permuteLifted π xG)

/-- Every output of `noiseOp (liftedChain n p)` is $S_n$-symmetric. -/
theorem isLiftedSymmetric_noiseOp_liftedChain (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (g : (Fin n → Bool) × GraphBits n → ℝ) :
    IsLiftedSymmetric (noiseOp (liftedChain n p hp0 hp1) g) := by
  rw [liftedChain, noiseOp_mul]
  exact isLiftedSymmetric_noiseOp_liftedPermuteChain n _

/-- `liftedPsi n q` is invariant under simultaneous vertex permutations. -/
theorem expectPMF_liftedPsi_permuteLifted (n : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (π : Equiv.Perm (Fin n)) (g : (Fin n → Bool) × GraphBits n → ℝ) :
    expectPMF (liftedPsi n q hq0 hq1) (fun p ↦ g (permuteLifted π p)) =
      expectPMF (liftedPsi n q hq0 hq1) g := by
  rw [expectPMF_liftedPsi, expectPMF_liftedPsi]
  have hG (x : Fin n → Bool) :
      expectPMF (erdosRenyi n) (fun G ↦ g (fun i ↦ x (π⁻¹ i), permuteGraph π G)) =
        expectPMF (erdosRenyi n) (fun G ↦ g (fun i ↦ x (π⁻¹ i), G)) := by
    simp only [expectPMF_eq_sum, erdosRenyi_eq_uniform, PMF.uniformOfFintype_apply]
    exact Equiv.sum_comp (permuteGraphEquiv π) fun G ↦
      ((Fintype.card (GraphBits n) : ℝ≥0∞)⁻¹).toReal * g (fun i ↦ x (π⁻¹ i), G)
  simp_rw [permuteLifted, hG, expectPMF_bernoulliPi, Cslib.BitString.bernoulliAverage]
  let e : (Fin n → Bool) ≃ (Fin n → Bool) := Equiv.arrowCongr π (Equiv.refl Bool)
  have he (x : Fin n → Bool) : e x = fun i ↦ x (π⁻¹ i) := rfl
  have hwt (x : Fin n → Bool) :
      Cslib.BitString.bernoulliWeight q x = Cslib.BitString.bernoulliWeight q (e x) := by
    simp only [Cslib.BitString.bernoulliWeight, he]
    exact (Equiv.prod_comp π⁻¹ fun i ↦ if x i = true then q else 1 - q).symm
  have hrew : (∑ x : Fin n → Bool, Cslib.BitString.bernoulliWeight q x *
        expectPMF (erdosRenyi n) (fun G ↦ g (fun i ↦ x (π⁻¹ i), G))) =
      ∑ x : Fin n → Bool, Cslib.BitString.bernoulliWeight q (e x) *
        expectPMF (erdosRenyi n) (fun G ↦ g (e x, G)) :=
    sum_congr rfl fun x _ ↦ by rw [hwt x, he x]
  rw [hrew]
  exact Equiv.sum_comp e fun x ↦ Cslib.BitString.bernoulliWeight q x *
    expectPMF (erdosRenyi n) (fun G ↦ g (x, G))

/-- `noiseOp (liftedPermuteChain n)` is a contraction on $L^2(\Psi)$. -/
theorem l2NormPMF_noiseOp_liftedPermuteChain_le (n : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (g : (Fin n → Bool) × GraphBits n → ℝ) :
    l2NormPMF (liftedPsi n q hq0 hq1) (noiseOp (liftedPermuteChain n) g) ≤
      l2NormPMF (liftedPsi n q hq0 hq1) g := by
  refine le_of_sq_le_sq ?_ (l2NormPMF_nonneg _ _)
  rw [l2NormPMF_sq, l2NormPMF_sq]
  have hpt (p : (Fin n → Bool) × GraphBits n) :
      noiseOp (liftedPermuteChain n) g p ^ 2 ≤
        expectPMF (PMF.uniformOfFintype (Equiv.Perm (Fin n)))
          (fun π ↦ g (permuteLifted π p) ^ 2) := by
    have hstep : noiseOp (liftedPermuteChain n) g p =
        expectPMF (PMF.uniformOfFintype (Equiv.Perm (Fin n))) (fun π ↦ g (permuteLifted π p)) := by
      rw [noiseOp_eq_stepOp, MarkovChain.stepOp_apply, ← expectPMF_eq_sum]
      exact expectPMF_map _ _ _
    rw [hstep]
    exact sq_expectPMF_le_expectPMF_sq _ _
  calc expectPMF (liftedPsi n q hq0 hq1) (fun p ↦ noiseOp (liftedPermuteChain n) g p ^ 2)
      ≤ expectPMF (liftedPsi n q hq0 hq1)
          (fun p ↦ expectPMF (PMF.uniformOfFintype (Equiv.Perm (Fin n)))
            (fun π ↦ g (permuteLifted π p) ^ 2)) := expectPMF_mono _ hpt
    _ = expectPMF (PMF.uniformOfFintype (Equiv.Perm (Fin n)))
          (fun π ↦ expectPMF (liftedPsi n q hq0 hq1) (fun p ↦ g (permuteLifted π p) ^ 2)) := by
        simp only [expectPMF_eq_sum, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun π _ ↦ sum_congr rfl fun p _ ↦ by ring
    _ = expectPMF (liftedPsi n q hq0 hq1) (fun p ↦ g p ^ 2) := by
        simp_rw [expectPMF_liftedPsi_permuteLifted n hq0 hq1 _ (fun p ↦ g p ^ 2), expectPMF_const]

end LiftedSpace

/-! ### Product Fourier Basis and Orthogonal Subspace Decomposition (`fact:sub-orth`) -/

section SubspaceDecomposition

/-- Product orthonormal character $\chi_A(G) \cdot \chi^q_S(x)$ on $L^2(\Psi)$. -/
@[expose] noncomputable def liftedChar (n : ℕ) (q : ℝ) (A : Finset (Edge n)) (S : Finset (Fin n))
    (p : (Fin n → Bool) × GraphBits n) : ℝ :=
  graphChi n A p.2 * pBiasedChar q S p.1

/-- Product formula for `liftedChar`. -/
theorem liftedChar_eq_mul (n : ℕ) (q : ℝ) (A : Finset (Edge n)) (S : Finset (Fin n))
    (p : (Fin n → Bool) × GraphBits n) :
    liftedChar n q A S p = graphChi n A p.2 * pBiasedChar q S p.1 :=
  rfl

/-- Fourier coefficient of `g` in the product basis `liftedChar`. -/
@[expose] noncomputable def liftedCoeff (n : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (g : (Fin n → Bool) × GraphBits n → ℝ) (A : Finset (Edge n)) (S : Finset (Fin n)) : ℝ :=
  innerPMF (liftedPsi n q hq0 hq1) g (liftedChar n q A S)

/-- Inner-product formula for `liftedCoeff`. -/
theorem liftedCoeff_eq_innerPMF (n : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (g : (Fin n → Bool) × GraphBits n → ℝ) (A : Finset (Edge n)) (S : Finset (Fin n)) :
    liftedCoeff n q hq0 hq1 g A S = innerPMF (liftedPsi n q hq0 hq1) g (liftedChar n q A S) :=
  rfl

/-- Orthonormality of `liftedChar` under `liftedPsi n q`. -/
theorem innerPMF_liftedPsi_liftedChar {n : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (A₁ A₂ : Finset (Edge n)) (S₁ S₂ : Finset (Fin n)) :
    innerPMF (liftedPsi n q hq0.le hq1.le) (liftedChar n q A₁ S₁) (liftedChar n q A₂ S₂) =
      if A₁ = A₂ ∧ S₁ = S₂ then 1 else 0 := by
  rw [innerPMF_eq_expectPMF]
  have hprod : (fun p : (Fin n → Bool) × GraphBits n ↦
        liftedChar n q A₁ S₁ p * liftedChar n q A₂ S₂ p) =
      fun p ↦ (pBiasedChar q S₁ p.1 * pBiasedChar q S₂ p.1) *
        (graphChi n A₁ p.2 * graphChi n A₂ p.2) := funext fun p ↦ by
    simp only [liftedChar]; ring
  rw [hprod,
    expectPMF_liftedPsi_mul (a := fun x ↦ pBiasedChar q S₁ x * pBiasedChar q S₂ x)
      (b := fun G ↦ graphChi n A₁ G * graphChi n A₂ G),
    expectPMF_bernoulliPi, bernoulliAverage_pBiasedChar_mul hq0 hq1, ← innerPMF_eq_expectPMF,
    innerPMF_erdosRenyi_graphChi]
  by_cases hA : A₁ = A₂ <;> by_cases hS : S₁ = S₂ <;> simp [hA, hS]

/-- Completeness / Fourier expansion in the `liftedChar` basis on $L^2(\Psi)$. -/
theorem sum_liftedCoeff_mul_liftedChar {n : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (g : (Fin n → Bool) × GraphBits n → ℝ) (p : (Fin n → Bool) × GraphBits n) :
    ∑ A : Finset (Edge n), ∑ S : Finset (Fin n),
      liftedCoeff n q hq0.le hq1.le g A S * liftedChar n q A S p = g p := by
  have hinner (A : Finset (Edge n)) :
      ∑ S : Finset (Fin n), liftedCoeff n q hq0.le hq1.le g A S * pBiasedChar q S p.1 =
        innerPMF (erdosRenyi n) (fun G ↦ g (p.1, G)) (graphChi n A) := by
    let hA : (Fin n → Bool) → ℝ := fun x ↦ innerPMF (erdosRenyi n) (fun G ↦ g (x, G)) (graphChi n A)
    have hcoeff (S : Finset (Fin n)) :
        liftedCoeff n q hq0.le hq1.le g A S = pBiasedCoeff q hA S := by
      rw [liftedCoeff, innerPMF_eq_expectPMF, expectPMF_liftedPsi, expectPMF_bernoulliPi,
        pBiasedCoeff_eq_bernoulliAverage]
      congr 1
      funext x
      have h1 : expectPMF (erdosRenyi n) (fun G ↦ g (x, G) * liftedChar n q A S (x, G)) =
          expectPMF (erdosRenyi n) (fun G ↦ (g (x, G) * graphChi n A G) * pBiasedChar q S x) := by
        congr 1; funext G; simp only [liftedChar]; ring
      rw [h1, expectPMF_mul_const]
      rfl
    simp_rw [hcoeff]
    exact sum_pBiasedCoeff_mul_char hq0 hq1 hA p.1
  have hpull (A : Finset (Edge n)) :
      ∑ S : Finset (Fin n), liftedCoeff n q hq0.le hq1.le g A S * liftedChar n q A S p =
        (∑ S : Finset (Fin n), liftedCoeff n q hq0.le hq1.le g A S * pBiasedChar q S p.1) *
          graphChi n A p.2 := by
    rw [sum_mul]
    refine sum_congr rfl fun S _ ↦ ?_
    simp only [liftedChar]; ring
  simp_rw [hpull, hinner]
  exact sum_innerPMF_mul_graphChi n (fun G ↦ g (p.1, G)) p.2

/-- Parseval identity for `liftedChar` under `liftedPsi n q`. -/
theorem expectPMF_liftedPsi_sq_eq_sum_liftedCoeff_sq {n : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (g : (Fin n → Bool) × GraphBits n → ℝ) :
    expectPMF (liftedPsi n q hq0.le hq1.le) (fun p ↦ g p ^ 2) =
      ∑ A : Finset (Edge n), ∑ S : Finset (Fin n), liftedCoeff n q hq0.le hq1.le g A S ^ 2 := by
  have hg : g = fun p ↦ ∑ A : Finset (Edge n), ∑ S : Finset (Fin n),
      liftedCoeff n q hq0.le hq1.le g A S * liftedChar n q A S p :=
    funext fun p ↦ (sum_liftedCoeff_mul_liftedChar hq0 hq1 g p).symm
  have h1 : expectPMF (liftedPsi n q hq0.le hq1.le) (fun p ↦ g p ^ 2) =
      innerPMF (liftedPsi n q hq0.le hq1.le) g g := by
    simp only [innerPMF_eq_expectPMF, sq]
  rw [h1]
  conv_lhs => arg 3; rw [hg]
  rw [innerPMF_eq_expectPMF]
  simp_rw [mul_sum, expectPMF_sum]
  refine sum_congr rfl fun A _ ↦ sum_congr rfl fun S _ ↦ ?_
  have hpt : (fun p ↦ g p * (liftedCoeff n q hq0.le hq1.le g A S * liftedChar n q A S p)) =
      fun p ↦ liftedCoeff n q hq0.le hq1.le g A S * (g p * liftedChar n q A S p) :=
    funext fun p ↦ by ring
  rw [hpt, expectPMF_const_mul, ← innerPMF_eq_expectPMF, ← liftedCoeff, sq]

/-- A pair `(A, B)` is valid iff `V(A) ∩ B = ∅` (`anti.tex:48`). -/
@[expose] def IsValidPair (n : ℕ) (A : Finset (Edge n)) (B : Finset (Fin n)) : Prop :=
  Disjoint (edgeVertices n A) B

/-- Disjointness characterization of `IsValidPair`. -/
theorem isValidPair_iff (n : ℕ) (A : Finset (Edge n)) (B : Finset (Fin n)) :
    IsValidPair n A B ↔ Disjoint (edgeVertices n A) B :=
  Iff.rfl

/-- Subspace $W_{A, B} \subseteq L^2(\Psi)$ (`anti.tex:48-51`): all functions of the form
$(x, G) \mapsto G_A \cdot \chi^q_B(x) \cdot r(x_{V(A)})$ where $r$ depends only on coordinates in
$V(A)$. -/
@[expose] noncomputable def WSubspace (n : ℕ) (q : ℝ) (A : Finset (Edge n)) (B : Finset (Fin n)) :
    Submodule ℝ (((Fin n → Bool) × GraphBits n) → ℝ) where
  carrier := {w | ∃ r : (Fin n → Bool) → ℝ,
    (∀ x y, (∀ v ∈ edgeVertices n A, x v = y v) → r x = r y) ∧
    w = fun p ↦ graphChi n A p.2 * pBiasedChar q B p.1 * r p.1}
  zero_mem' := ⟨0, fun _ _ _ ↦ rfl, funext fun _ ↦ by simp⟩
  add_mem' := by
    rintro _ _ ⟨r₁, hr₁, rfl⟩ ⟨r₂, hr₂, rfl⟩
    refine ⟨r₁ + r₂, fun x y hxy ↦ by simp [hr₁ x y hxy, hr₂ x y hxy], funext fun p ↦ ?_⟩
    simp only [Pi.add_apply]; ring
  smul_mem' := by
    rintro c _ ⟨r, hr, rfl⟩
    refine ⟨c • r, fun x y hxy ↦ by simp [hr x y hxy], funext fun p ↦ ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- If a function `r` on `Fin n → Bool` depends only on coordinates in `V`, then its $q$-biased
Fourier coefficients vanish outside `V.powerset`. -/
theorem pBiasedCoeff_eq_zero_of_not_subset {n : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {V : Finset (Fin n)} {r : (Fin n → Bool) → ℝ}
    (hr : ∀ x y, (∀ v ∈ V, x v = y v) → r x = r y)
    {U : Finset (Fin n)} (hU : ¬(U ⊆ V)) :
    pBiasedCoeff q r U = 0 := by
  obtain ⟨i₀, hi₀U, hi₀V⟩ : ∃ i₀ ∈ U, i₀ ∉ V := by
    by_contra h
    push Not at h
    exact hU fun i hi ↦ h i hi
  rw [pBiasedCoeff_eq_bernoulliAverage, Cslib.BitString.bernoulliAverage]
  -- Pair each `x` with `Function.update x i₀ (!x i₀)`; since `i₀ ∉ V`, `r` is unchanged while
  -- the bit `x i₀` averages out `pBiasedBitChar q (x i₀)` to `0`.
  let flip : (Fin n → Bool) → (Fin n → Bool) := fun x ↦ Function.update x i₀ (!x i₀)
  have hr_const (x : Fin n → Bool) : r x = r (Function.update x i₀ false) := by
    refine hr x (Function.update x i₀ false) fun v hv ↦ ?_
    have hne : v ≠ i₀ := fun heq ↦ hi₀V (heq ▸ hv)
    simp [hne]
  have hsplit : ∑ x : Fin n → Bool,
        Cslib.BitString.bernoulliWeight q x * (r x * pBiasedChar q U x) =
      ∑ x ∈ univ.filter (fun x : Fin n → Bool ↦ x i₀ = false),
        ((Cslib.BitString.bernoulliWeight q x * (r x * pBiasedChar q U x)) +
         (Cslib.BitString.bernoulliWeight q (Function.update x i₀ true) *
           (r (Function.update x i₀ true) * pBiasedChar q U (Function.update x i₀ true)))) := by
    have hpart : (univ : Finset (Fin n → Bool)) =
        univ.filter (fun x ↦ x i₀ = false) ∪ univ.filter (fun x ↦ x i₀ = true) := by
      ext x
      simp only [mem_univ, mem_union, mem_filter, true_and, true_iff]
      exact (Bool.eq_false_or_eq_true (x i₀)).symm
    have hdisj : Disjoint (univ.filter (fun x : Fin n → Bool ↦ x i₀ = false))
        (univ.filter (fun x : Fin n → Bool ↦ x i₀ = true)) := by
      rw [disjoint_filter]
      intro x _ hf ht; rw [hf] at ht; simp at ht
    conv_lhs => rw [hpart, sum_union hdisj]
    rw [sum_add_distrib]
    congr 1
    refine sum_bij (fun x _ ↦ Function.update x i₀ false) ?_ ?_ ?_ ?_
    · intro x _; simp
    · intro x₁ hx₁ x₂ hx₂ heq
      funext j
      by_cases hj : j = i₀
      · subst hj; rw [(mem_filter.mp hx₁).2, (mem_filter.mp hx₂).2]
      · simpa [hj] using congrFun heq j
    · intro y hy
      refine ⟨Function.update y i₀ true, by simp, ?_⟩
      funext j
      by_cases hj : j = i₀
      · subst hj; simp [(mem_filter.mp hy).2]
      · simp [hj]
    · intro x hx
      have hupd : Function.update (Function.update x i₀ false) i₀ true = x := by
        funext j
        by_cases hj : j = i₀
        · subst hj; simp [(mem_filter.mp hx).2]
        · simp [hj]
      rw [hupd]
  rw [hsplit]
  refine sum_eq_zero fun x hx ↦ ?_
  have hx0 : x i₀ = false := (mem_filter.mp hx).2
  have hreq : r (Function.update x i₀ true) = r x := by
    refine hr _ _ fun v hv ↦ ?_
    have hne : v ≠ i₀ := fun heq ↦ hi₀V (heq ▸ hv)
    simp [hne]
  have hwt_f : Cslib.BitString.bernoulliWeight q x =
      (1 - q) * ∏ j ∈ univ.erase i₀, (if x j = true then q else 1 - q) := by
    rw [Cslib.BitString.bernoulliWeight, ← mul_prod_erase univ _ (mem_univ i₀), hx0]
    simp
  have hwt_t : Cslib.BitString.bernoulliWeight q (Function.update x i₀ true) =
      q * ∏ j ∈ univ.erase i₀, (if x j = true then q else 1 - q) := by
    rw [Cslib.BitString.bernoulliWeight, ← mul_prod_erase univ _ (mem_univ i₀)]
    simp only [Function.update_self, ↓reduceIte]
    congr 1
    refine prod_congr rfl fun j hj ↦ ?_
    simp [(mem_erase.mp hj).1]
  have hchi_f : pBiasedChar q U x =
      pBiasedBitChar q false * ∏ j ∈ U.erase i₀, pBiasedBitChar q (x j) := by
    rw [pBiasedChar_eq_prod, ← mul_prod_erase U _ hi₀U, hx0]
  have hchi_t : pBiasedChar q U (Function.update x i₀ true) =
      pBiasedBitChar q true * ∏ j ∈ U.erase i₀, pBiasedBitChar q (x j) := by
    rw [pBiasedChar_eq_prod, ← mul_prod_erase U _ hi₀U]
    simp only [Function.update_self]
    congr 1
    refine prod_congr rfl fun j hj ↦ ?_
    simp [(mem_erase.mp hj).1]
  rw [hreq, hwt_f, hwt_t, hchi_f, hchi_t]
  have hmean := pBiasedBitChar_mean hq0 hq1
  linear_combination (∏ j ∈ univ.erase i₀, if x j = true then q else 1 - q) *
    (r x * ∏ j ∈ U.erase i₀, pBiasedBitChar q (x j)) * hmean

/-- Exact Fourier characterization of `WSubspace n q A B` for a valid pair `(A, B)`:
`w ∈ WSubspace n q A B` iff every `liftedChar n q A' S'` with `A' ≠ A` or
`S' \ V(A) ≠ B` has zero Fourier coefficient. -/
theorem mem_WSubspace_iff_liftedCoeff_eq_zero {n : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {A : Finset (Edge n)} {B : Finset (Fin n)} (hvalid : IsValidPair n A B)
    (w : (Fin n → Bool) × GraphBits n → ℝ) :
    w ∈ WSubspace n q A B ↔
      ∀ (A' : Finset (Edge n)) (S' : Finset (Fin n)),
        (A' ≠ A ∨ S' \ edgeVertices n A ≠ B) → liftedCoeff n q hq0.le hq1.le w A' S' = 0 := by
  classical
  constructor
  · rintro ⟨r, hr, rfl⟩ A' S' hne
    rw [liftedCoeff, innerPMF_eq_expectPMF]
    have hprod : (fun p : (Fin n → Bool) × GraphBits n ↦
          (graphChi n A p.2 * pBiasedChar q B p.1 * r p.1) * liftedChar n q A' S' p) =
        fun p ↦ (r p.1 * (pBiasedChar q B p.1 * pBiasedChar q S' p.1)) *
          (graphChi n A p.2 * graphChi n A' p.2) := funext fun p ↦ by
      simp only [liftedChar]; ring
    have hgraph : expectPMF (erdosRenyi n) (fun G ↦ graphChi n A G * graphChi n A' G) =
        if A = A' then 1 else 0 := innerPMF_erdosRenyi_graphChi n A A'
    rw [hprod,
      expectPMF_liftedPsi_mul (a := fun x ↦ r x * (pBiasedChar q B x * pBiasedChar q S' x))
        (b := fun G ↦ graphChi n A G * graphChi n A' G), hgraph]
    by_cases hAA' : A = A'
    · subst hAA'
      simp only [↓reduceIte, mul_one]
      have hSB : S' \ edgeVertices n A ≠ B := hne.resolve_left (fun h ↦ h rfl)
      -- Split `B` and `S'` on `V(A)` vs `V(A)ᶜ`: the product `χ^q_B * χ^q_{S'}` is
      -- `χ^q_{B} * χ^q_{S'\V(A)} * χ^q_{S'∩V(A)}`.
      have hdisjU : Disjoint (S' \ edgeVertices n A) (S' ∩ edgeVertices n A) := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        exact (mem_sdiff.mp hv1).2 (mem_inter.mp hv2).2
      have hS'eq : S' = (S' \ edgeVertices n A) ∪ (S' ∩ edgeVertices n A) := by
        ext v; by_cases hv : v ∈ edgeVertices n A <;> simp
      -- Expand `r(x) * χ^q_{S' ∩ V(A)}(x)` as a function depending ONLY on `V(A)`.
      let r' : (Fin n → Bool) → ℝ := fun x ↦ r x * pBiasedChar q (S' ∩ edgeVertices n A) x
      have hr' : ∀ x y, (∀ v ∈ edgeVertices n A, x v = y v) → r' x = r' y := by
        intro x y hxy
        simp only [r']
        rw [hr x y hxy]
        congr 1
        rw [pBiasedChar_eq_prod, pBiasedChar_eq_prod]
        exact prod_congr rfl fun v hv ↦ by rw [hxy v (mem_inter.mp hv).2]
      -- Now `E_x [ r'(x) * χ^q_B(x) * χ^q_{S'\V(A)}(x) ]`: since `B ≠ S'\V(A)` and both are
      -- disjoint from `V(A)`, there is some `i₀ ∉ V(A)` in `symmDiff B (S' \ V(A))`.
      have hsymm_ne : ∃ i₀, i₀ ∉ edgeVertices n A ∧
          ((i₀ ∈ B ∧ i₀ ∉ S' \ edgeVertices n A) ∨ (i₀ ∉ B ∧ i₀ ∈ S' \ edgeVertices n A)) := by
        by_contra hall
        push Not at hall
        apply hSB
        ext i
        by_cases hiV : i ∈ edgeVertices n A
        · have hiB : i ∉ B := Finset.disjoint_left.mp hvalid hiV
          simp [hiV, hiB]
        · have hi := hall i hiV
          constructor
          · intro h1; by_contra h2; exact hi.2 h2 h1
          · exact hi.1
      obtain ⟨i₀, hi₀V, hi₀⟩ := hsymm_ne
      rw [expectPMF_bernoulliPi]
      -- Expand `r'` in the `pBiasedChar` basis; every `U` with nonzero coeff satisfies `U ⊆ V(A)`,
      -- hence `pBiasedChar q U * pBiasedChar q B * pBiasedChar q (S' \ V(A))` has zero mean!
      have hr'_exp (x : Fin n → Bool) :
          r' x = ∑ U ∈ (edgeVertices n A).powerset, pBiasedCoeff q r' U * pBiasedChar q U x := by
        rw [← sum_pBiasedCoeff_mul_char hq0 hq1 r' x]
        symm
        refine sum_subset (subset_univ _) fun U _ hU ↦ ?_
        have hnot : ¬(U ⊆ edgeVertices n A) := by simpa [mem_powerset] using hU
        rw [pBiasedCoeff_eq_zero_of_not_subset hq0 hq1 hr' hnot, zero_mul]
      have hpt (x : Fin n → Bool) :
          r x * (pBiasedChar q B x * pBiasedChar q S' x) =
            ∑ U ∈ (edgeVertices n A).powerset,
              pBiasedCoeff q r' U * (pBiasedChar q (B ∪ U) x *
                pBiasedChar q (S' \ edgeVertices n A) x) := by
        have hS'char : pBiasedChar q S' x =
            pBiasedChar q (S' \ edgeVertices n A) x *
              pBiasedChar q (S' ∩ edgeVertices n A) x := by
          conv_lhs => rw [hS'eq]
          rw [pBiasedChar_eq_prod, prod_union hdisjU, pBiasedChar_eq_prod, pBiasedChar_eq_prod]
        have h1 : r x * (pBiasedChar q B x * pBiasedChar q S' x) =
            r' x * (pBiasedChar q B x * pBiasedChar q (S' \ edgeVertices n A) x) := by
          simp only [r', hS'char]; ring
        rw [h1, hr'_exp x, sum_mul]
        refine sum_congr rfl fun U hU ↦ ?_
        have hUV : U ⊆ edgeVertices n A := mem_powerset.mp hU
        have hdisjBU : Disjoint B U := Disjoint.symm (Disjoint.mono_left hUV hvalid)
        have hBU : pBiasedChar q (B ∪ U) x = pBiasedChar q B x * pBiasedChar q U x := by
          rw [pBiasedChar_eq_prod, prod_union hdisjBU, pBiasedChar_eq_prod, pBiasedChar_eq_prod]
        rw [hBU]; ring
      simp_rw [hpt, Cslib.BitString.bernoulliAverage_sum,
        Cslib.BitString.bernoulliAverage_const_mul,
        bernoulliAverage_pBiasedChar_mul hq0 hq1]
      refine sum_eq_zero fun U hU ↦ ?_
      have hUV : U ⊆ edgeVertices n A := mem_powerset.mp hU
      have hne' : B ∪ U ≠ S' \ edgeVertices n A := by
        intro heq
        rcases hi₀ with ⟨hB, hnot⟩ | ⟨hnot, hS'⟩
        · exact hnot (heq ▸ mem_union_left U hB)
        · rw [← heq] at hS'
          rcases mem_union.mp hS' with hB | hU'
          · exact hnot hB
          · exact hi₀V (hUV hU')
      simp [hne']
    · simp [hAA']
  · intro hzero
    -- Expand `w` in `liftedChar`: only `(A, B ∪ U)` with `U ⊆ V(A)` survive!
    let r : (Fin n → Bool) → ℝ := fun x ↦
      ∑ U ∈ (edgeVertices n A).powerset,
        liftedCoeff n q hq0.le hq1.le w A (B ∪ U) * pBiasedChar q U x
    refine ⟨r, ?_, ?_⟩
    · intro x y hxy
      refine sum_congr rfl fun U hU ↦ ?_
      congr 1
      rw [pBiasedChar_eq_prod, pBiasedChar_eq_prod]
      exact prod_congr rfl fun v hv ↦ by rw [hxy v (mem_powerset.mp hU hv)]
    · funext p
      rw [← sum_liftedCoeff_mul_liftedChar hq0 hq1 w p]
      rw [Finset.sum_eq_single A]
      · have hfilt : ∑ S : Finset (Fin n),
              liftedCoeff n q hq0.le hq1.le w A S * liftedChar n q A S p =
            ∑ S ∈ univ.filter (fun S : Finset (Fin n) ↦ S \ edgeVertices n A = B),
              liftedCoeff n q hq0.le hq1.le w A S * liftedChar n q A S p := by
          symm
          refine sum_subset (filter_subset _ _) fun S _ hS ↦ ?_
          have hne : S \ edgeVertices n A ≠ B := by simpa [mem_filter] using hS
          rw [hzero A S (Or.inr hne), zero_mul]
        rw [hfilt]
        have hbij : ∑ S ∈ univ.filter (fun S : Finset (Fin n) ↦ S \ edgeVertices n A = B),
              liftedCoeff n q hq0.le hq1.le w A S * liftedChar n q A S p =
            ∑ U ∈ (edgeVertices n A).powerset,
              liftedCoeff n q hq0.le hq1.le w A (B ∪ U) * liftedChar n q A (B ∪ U) p := by
          refine sum_bij (fun S _ ↦ S ∩ edgeVertices n A) ?_ ?_ ?_ ?_
          · intro S _; exact mem_powerset.mpr inter_subset_right
          · intro S₁ hS₁ S₂ hS₂ heq
            have h1 : S₁ \ edgeVertices n A = B := (mem_filter.mp hS₁).2
            have h2 : S₂ \ edgeVertices n A = B := (mem_filter.mp hS₂).2
            ext v
            by_cases hv : v ∈ edgeVertices n A
            · have hv1 : v ∈ S₁ ∩ edgeVertices n A ↔ v ∈ S₂ ∩ edgeVertices n A := by rw [heq]
              simpa [hv] using hv1
            · have hv1 : v ∈ S₁ \ edgeVertices n A ↔ v ∈ S₂ \ edgeVertices n A := by rw [h1, h2]
              simpa [hv] using hv1
          · intro U hU
            have hUV : U ⊆ edgeVertices n A := mem_powerset.mp hU
            refine ⟨B ∪ U, ?_, ?_⟩
            · simp only [mem_filter, mem_univ, true_and]
              ext v
              simp only [mem_sdiff, mem_union]
              constructor
              · rintro ⟨hB | hU', hv⟩
                · exact hB
                · exact False.elim (hv (hUV hU'))
              · intro hB
                exact ⟨Or.inl hB, Finset.disjoint_right.mp hvalid hB⟩
            · ext v
              simp only [mem_inter, mem_union]
              constructor
              · rintro ⟨hB | hU', hv⟩
                · exact False.elim (Finset.disjoint_left.mp hvalid hv hB)
                · exact hU'
              · intro hU'; exact ⟨Or.inr hU', hUV hU'⟩
          · intro S hS
            have h1 : S \ edgeVertices n A = B := (mem_filter.mp hS).2
            have hSeq : B ∪ (S ∩ edgeVertices n A) = S := by
              rw [← h1]; ext v; by_cases hv : v ∈ edgeVertices n A <;> simp
            rw [hSeq]
        rw [hbij]
        simp only [r, mul_sum]
        refine sum_congr rfl fun U hU ↦ ?_
        have hdisjBU : Disjoint B U :=
          Disjoint.symm (Disjoint.mono_left (mem_powerset.mp hU) hvalid)
        have hBU : pBiasedChar q (B ∪ U) p.1 = pBiasedChar q B p.1 * pBiasedChar q U p.1 := by
          rw [pBiasedChar_eq_prod, prod_union hdisjBU, pBiasedChar_eq_prod, pBiasedChar_eq_prod]
        simp only [liftedChar, hBU]; ring
      · intro A' _ hA'
        refine sum_eq_zero fun S _ ↦ ?_
        rw [hzero A' S (Or.inl hA'), zero_mul]
      · intro h; exact False.elim (h (mem_univ A))

/-- **Orthogonality part of `fact:sub-orth` (`anti.tex:54-56`)**: for distinct valid pairs
$(A_1, B_1) \neq (A_2, B_2)$, $W_{A_1, B_1} \perp W_{A_2, B_2}$ in $L^2(\Psi)$. -/
theorem fact_sub_orth_orthogonal {n : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {A₁ A₂ : Finset (Edge n)} {B₁ B₂ : Finset (Fin n)}
    (hv₁ : IsValidPair n A₁ B₁) (hv₂ : IsValidPair n A₂ B₂)
    (hne : A₁ ≠ A₂ ∨ B₁ ≠ B₂) {w₁ w₂ : (Fin n → Bool) × GraphBits n → ℝ}
    (hw₁ : w₁ ∈ WSubspace n q A₁ B₁) (hw₂ : w₂ ∈ WSubspace n q A₂ B₂) :
    innerPMF (liftedPsi n q hq0.le hq1.le) w₁ w₂ = 0 := by
  have h1 := (mem_WSubspace_iff_liftedCoeff_eq_zero hq0 hq1 hv₁ w₁).mp hw₁
  have h2 := (mem_WSubspace_iff_liftedCoeff_eq_zero hq0 hq1 hv₂ w₂).mp hw₂
  have hinner : innerPMF (liftedPsi n q hq0.le hq1.le) w₁ w₂ =
      ∑ A : Finset (Edge n), ∑ S : Finset (Fin n),
        liftedCoeff n q hq0.le hq1.le w₁ A S * liftedCoeff n q hq0.le hq1.le w₂ A S := by
    have hw2_eq : w₂ = fun p ↦ ∑ A : Finset (Edge n), ∑ S : Finset (Fin n),
        liftedCoeff n q hq0.le hq1.le w₂ A S * liftedChar n q A S p :=
      funext fun p ↦ (sum_liftedCoeff_mul_liftedChar hq0 hq1 w₂ p).symm
    conv_lhs => arg 3; rw [hw2_eq]
    rw [innerPMF_eq_expectPMF]
    simp_rw [mul_sum, expectPMF_sum]
    refine sum_congr rfl fun A _ ↦ sum_congr rfl fun S _ ↦ ?_
    have hpt : (fun p ↦ w₁ p * (liftedCoeff n q hq0.le hq1.le w₂ A S * liftedChar n q A S p)) =
        fun p ↦ liftedCoeff n q hq0.le hq1.le w₂ A S * (w₁ p * liftedChar n q A S p) :=
      funext fun p ↦ by ring
    rw [hpt, expectPMF_const_mul, ← innerPMF_eq_expectPMF, ← liftedCoeff, mul_comm]
  rw [hinner]
  refine sum_eq_zero fun A _ ↦ sum_eq_zero fun S _ ↦ ?_
  by_cases hc1 : A = A₁ ∧ S \ edgeVertices n A₁ = B₁
  · rcases hc1 with ⟨rfl, hB1⟩
    have hc2 : A ≠ A₂ ∨ S \ edgeVertices n A₂ ≠ B₂ := by
      rcases hne with hA | hB
      · exact Or.inl hA
      · by_cases hA : A = A₂
        · subst hA; exact Or.inr (hB1.symm ▸ hB)
        · exact Or.inl hA
    rw [h2 A S hc2, mul_zero]
  · have hc1' : A ≠ A₁ ∨ S \ edgeVertices n A₁ ≠ B₁ := by tauto
    rw [h1 A S hc1', zero_mul]

/-- Every lifted basis character `liftedChar n q A S` lies in `WSubspace n q A (S \ V(A))`. -/
private theorem liftedChar_mem_WSubspace (n : ℕ) (q : ℝ)
    (A : Finset (Edge n)) (S : Finset (Fin n)) :
    liftedChar n q A S ∈ WSubspace n q A (S \ edgeVertices n A) := by
  classical
  let B := S \ edgeVertices n A
  refine ⟨pBiasedChar q (S ∩ edgeVertices n A), ?_, ?_⟩
  · intro x y hxy
    rw [pBiasedChar_eq_prod, pBiasedChar_eq_prod]
    exact prod_congr rfl fun v hv ↦ by rw [hxy v (mem_inter.mp hv).2]
  · funext p
    have hdisj : Disjoint B (S ∩ edgeVertices n A) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2; exact (mem_sdiff.mp hv1).2 (mem_inter.mp hv2).2
    have hSeq : S = B ∪ (S ∩ edgeVertices n A) := by
      ext v; by_cases hv : v ∈ edgeVertices n A <;> simp [B]
    simp only [liftedChar]
    conv_lhs => rw [hSeq]
    rw [pBiasedChar_eq_prod, prod_union hdisj, pBiasedChar_eq_prod, pBiasedChar_eq_prod]
    ring

/-- **Spanning part of `fact:sub-orth` (`anti.tex:54-56`)**: the subspaces $\{W_{A, B}\}$ for
valid pairs $(A, B)$ span all of $L^2(\Psi)$. -/
theorem fact_sub_orth_span {n : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (⨆ (A : Finset (Edge n)) (B : Finset (Fin n)) (_ : IsValidPair n A B),
      WSubspace n q A B) = ⊤ := by
  classical
  rw [eq_top_iff]
  intro g _
  have hg : g = ∑ A : Finset (Edge n), ∑ S : Finset (Fin n),
      liftedCoeff n q hq0.le hq1.le g A S • liftedChar n q A S := by
    funext p
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact (sum_liftedCoeff_mul_liftedChar hq0 hq1 g p).symm
  rw [hg]
  refine Submodule.sum_mem _ fun A _ ↦ Submodule.sum_mem _ fun S _ ↦ Submodule.smul_mem _ _ ?_
  let B := S \ edgeVertices n A
  have hvalid : IsValidPair n A B := by
    rw [IsValidPair, Finset.disjoint_right]
    intro v hv; exact (mem_sdiff.mp hv).2
  have hsub : WSubspace n q A B ≤
      ⨆ (A' : Finset (Edge n)) (B' : Finset (Fin n)) (_ : IsValidPair n A' B'),
        WSubspace n q A' B' :=
    le_iSup_of_le A (le_iSup_of_le B (le_iSup_of_le hvalid le_rfl))
  exact hsub (liftedChar_mem_WSubspace n q A S)

/-- Graded subspace
$W_k = \mathrm{Span}\{W_{A, B} : (A, B)\ \mathrm{valid},\ |V(A)| + |B| = k\}$. -/
@[expose] noncomputable def WGraded (n : ℕ) (q : ℝ) (k : ℕ) :
    Submodule ℝ (((Fin n → Bool) × GraphBits n) → ℝ) :=
  ⨆ (A : Finset (Edge n)) (B : Finset (Fin n)) (_ : IsValidPair n A B)
    (_ : (edgeVertices n A).card + B.card = k), WSubspace n q A B

/-- Low-degree lifted subspace $\mathrm{Span}\{W_{A, B} : |V(A)| + |B| \le D\}$. -/
@[expose] noncomputable def WLeq (n : ℕ) (q : ℝ) (D : ℕ) :
    Submodule ℝ (((Fin n → Bool) × GraphBits n) → ℝ) :=
  ⨆ (A : Finset (Edge n)) (B : Finset (Fin n)) (_ : IsValidPair n A B)
    (_ : (edgeVertices n A).card + B.card ≤ D), WSubspace n q A B

/-- Supremum characterization of `WLeq`. -/
theorem WLeq_eq_iSup (n : ℕ) (q : ℝ) (D : ℕ) :
    WLeq n q D =
      ⨆ (A : Finset (Edge n)) (B : Finset (Fin n)) (_ : IsValidPair n A B)
        (_ : (edgeVertices n A).card + B.card ≤ D), WSubspace n q A B :=
  rfl

/-- High-degree lifted subspace $\mathrm{Span}\{W_{A, B} : |V(A)| + |B| > D\}$. -/
@[expose] noncomputable def WGt (n : ℕ) (q : ℝ) (D : ℕ) :
    Submodule ℝ (((Fin n → Bool) × GraphBits n) → ℝ) :=
  ⨆ (A : Finset (Edge n)) (B : Finset (Fin n)) (_ : IsValidPair n A B)
    (_ : D < (edgeVertices n A).card + B.card), WSubspace n q A B

/-- Effective lifted degree of a Fourier basis element `(A, S)`:
`|V(A) ∪ S| = |V(A)| + |S \ V(A)|`. -/
@[expose] noncomputable def liftedDeg (n : ℕ) (A : Finset (Edge n)) (S : Finset (Fin n)) : ℕ :=
  (edgeVertices n A).card + (S \ edgeVertices n A).card

/-- Cardinality-sum formula for `liftedDeg`. -/
theorem liftedDeg_eq_add (n : ℕ) (A : Finset (Edge n)) (S : Finset (Fin n)) :
    liftedDeg n A S = (edgeVertices n A).card + (S \ edgeVertices n A).card :=
  rfl

/-- Membership in `WLeq n q D` is equivalent to vanishing of Fourier coefficients with
`liftedDeg n A S > D`. -/
theorem mem_WLeq_iff {n : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (D : ℕ)
    (w : (Fin n → Bool) × GraphBits n → ℝ) :
    w ∈ WLeq n q D ↔
      ∀ A S, D < liftedDeg n A S → liftedCoeff n q hq0.le hq1.le w A S = 0 := by
  classical
  constructor
  · intro hw A S hdeg
    have hsub : WLeq n q D ≤ LinearMap.ker
        ({ toFun := fun f ↦ liftedCoeff n q hq0.le hq1.le f A S
           map_add' := fun f₁ f₂ ↦ innerPMF_add_left _ _ _ _
           map_smul' := fun c f ↦ by
             simpa [liftedCoeff, Pi.smul_def, smul_eq_mul] using
               innerPMF_const_mul_left (liftedPsi n q hq0.le hq1.le) c f
                 (liftedChar n q A S) } : (((Fin n → Bool) × GraphBits n) → ℝ) →ₗ[ℝ] ℝ) := by
      rw [WLeq, iSup_le_iff]; intro A₀
      rw [iSup_le_iff]; intro B₀
      rw [iSup_le_iff]; intro hv₀
      rw [iSup_le_iff]; intro hle₀ f hf
      change liftedCoeff n q hq0.le hq1.le f A S = 0
      refine (mem_WSubspace_iff_liftedCoeff_eq_zero hq0 hq1 hv₀ f).mp hf A S ?_
      by_cases hA : A = A₀
      · subst hA
        right
        intro hB
        rw [liftedDeg, hB] at hdeg
        omega
      · exact Or.inl hA
    exact hsub hw
  · intro hzero
    have hw : w = ∑ A : Finset (Edge n), ∑ S ∈ univ.filter (fun S ↦ liftedDeg n A S ≤ D),
        liftedCoeff n q hq0.le hq1.le w A S • liftedChar n q A S := by
      funext p
      rw [← sum_liftedCoeff_mul_liftedChar hq0 hq1 w p]
      simp only [Finset.sum_apply, sum_filter]
      refine sum_congr rfl fun A _ ↦ sum_congr rfl fun S _ ↦ ?_
      by_cases hS : liftedDeg n A S ≤ D
      · simp [hS]
      · simp [hS, hzero A S (not_le.mp hS)]
    rw [hw]
    refine Submodule.sum_mem _ fun A _ ↦ Submodule.sum_mem _ fun S hS ↦
      Submodule.smul_mem _ _ ?_
    let B := S \ edgeVertices n A
    have hvalid : IsValidPair n A B := by
      rw [IsValidPair, Finset.disjoint_right]
      intro v hv; exact (mem_sdiff.mp hv).2
    have hle : (edgeVertices n A).card + B.card ≤ D := (mem_filter.mp hS).2
    have hsub : WSubspace n q A B ≤ WLeq n q D :=
      le_iSup_of_le A (le_iSup_of_le B (le_iSup_of_le hvalid (le_iSup_of_le hle le_rfl)))
    exact hsub (liftedChar_mem_WSubspace n q A S)

/-- Membership in `WGt n q D` is equivalent to vanishing of Fourier coefficients with
`liftedDeg n A S ≤ D`. -/
theorem mem_WGt_iff {n : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (D : ℕ)
    (w : (Fin n → Bool) × GraphBits n → ℝ) :
    w ∈ WGt n q D ↔
      ∀ A S, liftedDeg n A S ≤ D → liftedCoeff n q hq0.le hq1.le w A S = 0 := by
  classical
  constructor
  · intro hw A S hdeg
    have hsub : WGt n q D ≤ LinearMap.ker
        ({ toFun := fun f ↦ liftedCoeff n q hq0.le hq1.le f A S
           map_add' := fun f₁ f₂ ↦ innerPMF_add_left _ _ _ _
           map_smul' := fun c f ↦ by
             simpa [liftedCoeff, Pi.smul_def, smul_eq_mul] using
               innerPMF_const_mul_left (liftedPsi n q hq0.le hq1.le) c f
                 (liftedChar n q A S) } : (((Fin n → Bool) × GraphBits n) → ℝ) →ₗ[ℝ] ℝ) := by
      rw [WGt, iSup_le_iff]; intro A₀
      rw [iSup_le_iff]; intro B₀
      rw [iSup_le_iff]; intro hv₀
      rw [iSup_le_iff]; intro hgt₀ f hf
      change liftedCoeff n q hq0.le hq1.le f A S = 0
      refine (mem_WSubspace_iff_liftedCoeff_eq_zero hq0 hq1 hv₀ f).mp hf A S ?_
      by_cases hA : A = A₀
      · subst hA
        right
        intro hB
        rw [liftedDeg, hB] at hdeg
        omega
      · exact Or.inl hA
    exact hsub hw
  · intro hzero
    have hw : w = ∑ A : Finset (Edge n), ∑ S ∈ univ.filter (fun S ↦ D < liftedDeg n A S),
        liftedCoeff n q hq0.le hq1.le w A S • liftedChar n q A S := by
      funext p
      rw [← sum_liftedCoeff_mul_liftedChar hq0 hq1 w p]
      simp only [Finset.sum_apply, sum_filter]
      refine sum_congr rfl fun A _ ↦ sum_congr rfl fun S _ ↦ ?_
      by_cases hS : D < liftedDeg n A S
      · simp [hS]
      · simp [hS, hzero A S (not_lt.mp hS)]
    rw [hw]
    refine Submodule.sum_mem _ fun A _ ↦ Submodule.sum_mem _ fun S hS ↦
      Submodule.smul_mem _ _ ?_
    let B := S \ edgeVertices n A
    have hvalid : IsValidPair n A B := by
      rw [IsValidPair, Finset.disjoint_right]
      intro v hv; exact (mem_sdiff.mp hv).2
    have hgt : D < (edgeVertices n A).card + B.card := (mem_filter.mp hS).2
    have hsub : WSubspace n q A B ≤ WGt n q D :=
      le_iSup_of_le A (le_iSup_of_le B (le_iSup_of_le hvalid (le_iSup_of_le hgt le_rfl)))
    exact hsub (liftedChar_mem_WSubspace n q A S)

/-- `WLeq n q D` and `WGt n q D` are orthogonal in $L^2(\Psi)$. -/
theorem innerPMF_eq_zero_of_mem_WLeq_WGt {n : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (D : ℕ)
    {u v : (Fin n → Bool) × GraphBits n → ℝ} (hu : u ∈ WLeq n q D) (hv : v ∈ WGt n q D) :
    innerPMF (liftedPsi n q hq0.le hq1.le) u v = 0 := by
  have h1 := (mem_WLeq_iff hq0 hq1 D u).mp hu
  have h2 := (mem_WGt_iff hq0 hq1 D v).mp hv
  have hv_eq : v = fun p ↦ ∑ A : Finset (Edge n), ∑ S : Finset (Fin n),
      liftedCoeff n q hq0.le hq1.le v A S * liftedChar n q A S p :=
    funext fun p ↦ (sum_liftedCoeff_mul_liftedChar hq0 hq1 v p).symm
  conv_lhs => arg 3; rw [hv_eq]
  rw [innerPMF_eq_expectPMF]
  simp_rw [mul_sum, expectPMF_sum]
  refine sum_eq_zero fun A _ ↦ sum_eq_zero fun S _ ↦ ?_
  have hpt : (fun p ↦ u p * (liftedCoeff n q hq0.le hq1.le v A S * liftedChar n q A S p)) =
      fun p ↦ liftedCoeff n q hq0.le hq1.le v A S * (u p * liftedChar n q A S p) :=
    funext fun p ↦ by ring
  rw [hpt, expectPMF_const_mul, ← innerPMF_eq_expectPMF, ← liftedCoeff]
  rcases le_or_gt (liftedDeg n A S) D with hle | hgt
  · rw [h2 A S hle, zero_mul]
  · rw [h1 A S hgt, mul_zero]

/-- Orthogonal projection onto `WLeq n q D`. -/
@[expose] noncomputable def projWLeq {n : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (D : ℕ)
    (g : (Fin n → Bool) × GraphBits n → ℝ) (p : (Fin n → Bool) × GraphBits n) : ℝ :=
  ∑ A : Finset (Edge n), ∑ S ∈ univ.filter (fun S ↦ liftedDeg n A S ≤ D),
    liftedCoeff n q hq0 hq1 g A S * liftedChar n q A S p

/-- Orthogonal projection onto `WGt n q D`. -/
@[expose] noncomputable def projWGt {n : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (D : ℕ)
    (g : (Fin n → Bool) × GraphBits n → ℝ) (p : (Fin n → Bool) × GraphBits n) : ℝ :=
  ∑ A : Finset (Edge n), ∑ S ∈ univ.filter (fun S ↦ D < liftedDeg n A S),
    liftedCoeff n q hq0 hq1 g A S * liftedChar n q A S p

/-- `g = projWLeq g + projWGt g` (`anti.tex:69-70`). -/
theorem projWLeq_add_projWGt {n : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (D : ℕ)
    (g : (Fin n → Bool) × GraphBits n → ℝ) :
    projWLeq hq0.le hq1.le D g + projWGt hq0.le hq1.le D g = g := by
  classical
  funext p
  simp only [Pi.add_apply, projWLeq, projWGt, ← sum_add_distrib]
  rw [← sum_liftedCoeff_mul_liftedChar hq0 hq1 g p]
  refine sum_congr rfl fun A _ ↦ ?_
  have hfilt : univ.filter (fun S : Finset (Fin n) ↦ D < liftedDeg n A S) =
      univ.filter (fun S ↦ ¬(liftedDeg n A S ≤ D)) :=
    filter_congr fun S _ ↦ not_le.symm
  rw [hfilt, sum_filter_add_sum_filter_not]

/-- `projWLeq g ∈ WLeq n q D`. -/
theorem projWLeq_mem {n : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (D : ℕ)
    (g : (Fin n → Bool) × GraphBits n → ℝ) :
    projWLeq hq0.le hq1.le D g ∈ WLeq n q D := by
  classical
  rw [mem_WLeq_iff hq0 hq1 D]
  intro A S hdeg
  rw [liftedCoeff, innerPMF_eq_expectPMF]
  have hpt (p : (Fin n → Bool) × GraphBits n) :
      projWLeq hq0.le hq1.le D g p * liftedChar n q A S p =
        ∑ A' : Finset (Edge n), ∑ S' ∈ univ.filter (fun S' ↦ liftedDeg n A' S' ≤ D),
          liftedCoeff n q hq0.le hq1.le g A' S' *
            (liftedChar n q A' S' p * liftedChar n q A S p) := by
    simp only [projWLeq, sum_mul]
    exact sum_congr rfl fun A' _ ↦ sum_congr rfl fun S' _ ↦ by ring
  simp_rw [hpt, expectPMF_sum, expectPMF_const_mul]
  refine sum_eq_zero fun A' _ ↦ sum_eq_zero fun S' hS' ↦ ?_
  rw [← innerPMF_eq_expectPMF, innerPMF_liftedPsi_liftedChar hq0 hq1]
  have hne : ¬(A' = A ∧ S' = S) := by
    rintro ⟨rfl, rfl⟩
    exact absurd (mem_filter.mp hS').2 (not_le.mpr hdeg)
  simp [hne]

/-- `projWGt g ∈ WGt n q D`. -/
theorem projWGt_mem {n : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (D : ℕ)
    (g : (Fin n → Bool) × GraphBits n → ℝ) :
    projWGt hq0.le hq1.le D g ∈ WGt n q D := by
  classical
  rw [mem_WGt_iff hq0 hq1 D]
  intro A S hdeg
  rw [liftedCoeff, innerPMF_eq_expectPMF]
  have hpt (p : (Fin n → Bool) × GraphBits n) :
      projWGt hq0.le hq1.le D g p * liftedChar n q A S p =
        ∑ A' : Finset (Edge n), ∑ S' ∈ univ.filter (fun S' ↦ D < liftedDeg n A' S'),
          liftedCoeff n q hq0.le hq1.le g A' S' *
            (liftedChar n q A' S' p * liftedChar n q A S p) := by
    simp only [projWGt, sum_mul]
    exact sum_congr rfl fun A' _ ↦ sum_congr rfl fun S' _ ↦ by ring
  simp_rw [hpt, expectPMF_sum, expectPMF_const_mul]
  refine sum_eq_zero fun A' _ ↦ sum_eq_zero fun S' hS' ↦ ?_
  rw [← innerPMF_eq_expectPMF, innerPMF_liftedPsi_liftedChar hq0 hq1]
  have hne : ¬(A' = A ∧ S' = S) := by
    rintro ⟨rfl, rfl⟩
    exact absurd (mem_filter.mp hS').2 (not_lt.mpr hdeg)
  simp [hne]

end SubspaceDecomposition

end Papers.arxiv_2505_01990
