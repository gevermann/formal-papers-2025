module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Alcalde, Giovanni Fantuzzi, Enrique
   Zuazua, "Exact Sequence Interpolation with Transformers", arXiv:2502.02270 (v4),
   https://arxiv.org/abs/2502.02270v4, DOI: https://doi.org/10.1007/s44439-026-00005-y. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_02270.Architecture

/-!
# Asymptotics of Hardmax Self-Attention Dynamics

This module formalizes, under standard Lean axioms, the discrete-time hardmax self-attention
dynamics and asymptotic concentration results from Section 4.1 of Albert Alcalde, Giovanni
Fantuzzi, and Enrique Zuazua, *Exact Sequence Interpolation with Transformers*
(`arXiv:2502.02270v4`), together with the box-to-upper-corner collapse specialization used in
Section 5.4.

## Main declarations

* `hardmaxDynamics`, `standardHardmaxSA`:
  discrete-time hardmax self-attention iteration and $(\rho, V, A) = (1 - \gamma, \gamma I_d, A)$.
* `posOrthant`, `negOrthant`,
  `openHypercube`, `closedHypercube`,
  `upperCornerSet`, `onesVec`,
  `hypersphere`: geometric regions in $\mathbb{R}^d$.
* `rankOneEquilibrium`,
  `hardmaxDynamics_rankOne_eq`,
  `tendsto_hardmaxDynamics_rankOne`,
  `hardmaxDynamics_rankOne_one_of_gamma_eq_one`,
  `rankOneEquilibrium_cluster_card_add`,
  `lemma_rank1_asymptotics`: two-cluster convergence, positive cluster counts, and
  $\gamma = 1$ one-step collapse for rank-one score matrix $A = v v^\top$.
* `hardmaxCluster_scalar_eq_singleton_of_openHypercube`,
  `hardmaxDynamics_fullConc_eq`,
  `tendsto_hardmaxDynamics_fullConc`,
  `hardmaxDynamics_fullConc_of_gamma_eq_one`: full clustering for
  $A = \xi I_d$ ($\xi > 0$).
* `hardmaxCluster_scalar_eq_singleton_self_of_hypersphere`,
  `hardmaxDynamics_noConc_eq`: exact equilibrium on $S_R$.
* `partialClusterEquilibrium`,
  `exists_perm_partialClusterEquilibrium`,
  `hardmaxDynamics_partialConc_general_eq`,
  `tendsto_hardmaxDynamics_partialConc_general`,
  `tendsto_hardmaxDynamics_partialConc`,
  `hardmaxDynamics_partialConc_one_of_gamma_eq_one`,
  `evalHardmax_collapse_box_upperCorner`: partial clustering, permutation characterization, and
  one-step box/upper-corner collapse.
* `exists_witness_rank1_asymptotics`,
  `exists_witness_fullConc`,
  `exists_witness_noConc`,
  `exists_witness_partialConc`: concrete $\mathbb{R}^2$ non-vacuity witnesses.

## Source correspondence

* Section 4.1:
  `hardmaxDynamics`, `standardHardmaxSA`, `posOrthant`, `negOrthant`, `openHypercube`,
  `closedHypercube`, `onesVec`, `hypersphere`.
* Lemma 4.1: `rankOneEquilibrium`,
  `hardmaxDynamics_rankOne_eq`, `tendsto_hardmaxDynamics_rankOne`,
  `hardmaxDynamics_rankOne_one_of_gamma_eq_one`, `rankOneEquilibrium_mem_pair`,
  `rankOneEquilibrium_cluster_card_add`, `lemma_rank1_asymptotics`,
  `exists_witness_rank1_asymptotics`.
* Lemma 4.2:
  `hardmaxCluster_scalar_eq_singleton_of_openHypercube`, `hardmaxDynamics_fullConc_eq`,
  `tendsto_hardmaxDynamics_fullConc`, `hardmaxDynamics_fullConc_of_gamma_eq_one`,
  `exists_witness_fullConc`.
* Lemma 4.3:
  `hardmaxCluster_scalar_eq_singleton_self_of_hypersphere`, `evalHardmax_standardHardmaxSA_noConc`,
  `hardmaxDynamics_noConc_eq`, `exists_witness_noConc`.
* Lemma 4.4 (`\label{lem:partialConc}`, leader index set $\mathcal{I} = \{i_1, \dots, i_m\}$):
  `partialClusterEquilibrium`, `range_partialClusterEquilibrium`,
  `ncard_range_partialClusterEquilibrium`, `card_filter_eq_leader_partialClusterEquilibrium`,
  `exists_perm_partialClusterEquilibrium`, `hardmaxCluster_scalar_partialConc_eq`,
  `hardmaxDynamics_partialConc_general_eq`, `tendsto_hardmaxDynamics_partialConc_general`,
  `hardmaxDynamics_partialConc_eq`, `tendsto_hardmaxDynamics_partialConc`,
  `hardmaxDynamics_partialConc_one_of_gamma_eq_one`, `exists_witness_partialConc`.
* Section 5.2 & 5.4:
  `closedHypercube`, `upperCornerSet`, `hardmaxCluster_collapse_box_upperCorner`,
  `evalHardmax_collapse_box_upperCorner_scalar`, `evalHardmax_collapse_box_upperCorner`.

## Formalization notes

None.
-/

@[expose] public section

open scoped RealInnerProductSpace Matrix BigOperators Topology

namespace Papers.arxiv_2502_02270

/-! ### Discrete-Time Hardmax Self-Attention Dynamics and Geometric Sets -/

/-- Discrete-time dynamics obtained by repeatedly applying a hardmax self-attention layer `p`
starting from the initial token sequence `X₀`. -/
noncomputable def hardmaxDynamics {d n : ℕ} (p : SALayer d) (X₀ : TokenSeq d n) :
    ℕ → TokenSeq d n
  | 0 => X₀
  | k + 1 => p.evalHardmax (hardmaxDynamics p X₀ k)

/-- At step `0`, the hardmax dynamics equal the initial token sequence `X₀`. -/
@[simp] theorem hardmaxDynamics_zero {d n : ℕ} (p : SALayer d) (X₀ : TokenSeq d n) :
    hardmaxDynamics p X₀ 0 = X₀ := rfl

/-- At step `k + 1`, the hardmax dynamics apply `p.evalHardmax` to step `k`. -/
@[simp] theorem hardmaxDynamics_succ {d n : ℕ} (p : SALayer d) (X₀ : TokenSeq d n) (k : ℕ) :
    hardmaxDynamics p X₀ (k + 1) = p.evalHardmax (hardmaxDynamics p X₀ k) := rfl

/-- Standard residual-interpolating hardmax self-attention parameters
$(\rho, V, A) = (1 - \gamma, \gamma I_d, A)$. -/
noncomputable def standardHardmaxSA {d : ℕ} (γ : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    SALayer d :=
  ⟨1 - γ, γ • (1 : Matrix (Fin d) (Fin d) ℝ), A⟩

/-- The residual weight of `standardHardmaxSA γ A` is `1 - γ`. -/
@[simp] theorem standardHardmaxSA_ρ {d : ℕ} (γ : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    (standardHardmaxSA γ A).ρ = 1 - γ := rfl

/-- The value matrix of `standardHardmaxSA γ A` is $\gamma I_d$. -/
@[simp] theorem standardHardmaxSA_V {d : ℕ} (γ : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    (standardHardmaxSA γ A).V = γ • (1 : Matrix (Fin d) (Fin d) ℝ) := rfl

/-- The score matrix of `standardHardmaxSA γ A` is `A`. -/
@[simp] theorem standardHardmaxSA_A {d : ℕ} (γ : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    (standardHardmaxSA γ A).A = A := rfl

/-- When all tokens indexed by $\mathcal{C}_i(X, A)$ equal `c`, the hardmax attention mean
$\mathcal{M}^0_i(X, A)$ equals `c`. -/
theorem hardmaxMean_eq_const_of_forall_mem {d n : ℕ} (X : TokenSeq d n)
    (A : Matrix (Fin d) (Fin d) ℝ) (i : Fin n) (c : Token d)
    (hc : ∀ ℓ ∈ hardmaxCluster X A i, X ℓ = c) :
    hardmaxMean X A i = c := by
  classical
  have hne : NeZero n := ⟨i.pos.ne'⟩
  have hm : hardmaxMean X A i = ∑ ℓ : Fin n, hardmaxWeight X A i ℓ • X ℓ := rfl
  have hw : ∀ ℓ : Fin n, hardmaxWeight X A i ℓ =
      if ℓ ∈ hardmaxCluster X A i then ((hardmaxCluster X A i).card : ℝ)⁻¹ else 0 :=
    fun _ ↦ rfl
  rw [hm]
  calc ∑ ℓ : Fin n, hardmaxWeight X A i ℓ • X ℓ
      = ∑ ℓ : Fin n, (if ℓ ∈ hardmaxCluster X A i then
          ((hardmaxCluster X A i).card : ℝ)⁻¹ else 0) • X ℓ :=
        Finset.sum_congr rfl fun ℓ _ ↦ by rw [hw ℓ]
    _ = ∑ ℓ ∈ hardmaxCluster X A i, ((hardmaxCluster X A i).card : ℝ)⁻¹ • X ℓ := by
        simp_rw [ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter]
    _ = ∑ ℓ ∈ hardmaxCluster X A i, ((hardmaxCluster X A i).card : ℝ)⁻¹ • c :=
        Finset.sum_congr rfl fun ℓ hℓ ↦ by rw [hc ℓ hℓ]
    _ = c := by
        rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
        have hcard : ((hardmaxCluster X A i).card : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (hardmaxCluster_nonempty X A i).card_ne_zero
        rw [mul_inv_cancel₀ hcard, one_smul]

/-- Evaluation of a hardmax self-attention layer at `i` when every index in
$\mathcal{C}_i(X, p.A)$ carries the same token `c`. -/
theorem evalHardmax_apply_of_forall_mem_hardmaxCluster {d n : ℕ} (p : SALayer d)
    (X : TokenSeq d n) (i : Fin n) (c : Token d)
    (hc : ∀ ℓ ∈ hardmaxCluster X p.A i, X ℓ = c) :
    p.evalHardmax X i = p.ρ • X i + matVec p.V c := by
  have hev : p.evalHardmax X i = p.ρ • X i + matVec p.V (hardmaxMean X p.A i) := rfl
  rw [hev, hardmaxMean_eq_const_of_forall_mem X p.A i c hc]

/-- Evaluation of `standardHardmaxSA γ A` at `i` when every index in $\mathcal{C}_i(X, A)$
carries the same token `c`. -/
theorem standardHardmaxSA_evalHardmax_of_forall_mem {d n : ℕ} (γ : ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (X : TokenSeq d n) (i : Fin n) (c : Token d)
    (hc : ∀ ℓ ∈ hardmaxCluster X A i, X ℓ = c) :
    (standardHardmaxSA γ A).evalHardmax X i = (1 - γ) • X i + γ • c := by
  rw [evalHardmax_apply_of_forall_mem_hardmaxCluster (standardHardmaxSA γ A) X i c hc]; simp

/-- Evaluation of `standardHardmaxSA γ A` at `i` when the hardmax cluster is `{j}`. -/
theorem standardHardmaxSA_evalHardmax_of_singleton {d n : ℕ} (γ : ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (X : TokenSeq d n) {i j : Fin n}
    (h : hardmaxCluster X A i = {j}) :
    (standardHardmaxSA γ A).evalHardmax X i = (1 - γ) • X i + γ • X j := by
  rw [SALayer.evalHardmax_apply_of_singleton (standardHardmaxSA γ A) X h]; simp

/-- The strict positive orthant $\mathbb{R}_{>0}^d$ in $\mathbb{R}^d$. -/
def posOrthant (d : ℕ) : Set (Token d) := {x : Token d | ∀ c : Fin d, 0 < x.ofLp c}

/-- Membership characterization for `posOrthant d`. -/
@[simp] theorem mem_posOrthant_iff {d : ℕ} {x : Token d} :
    x ∈ posOrthant d ↔ ∀ c : Fin d, 0 < x.ofLp c := Iff.rfl

/-- The strict negative orthant $\mathbb{R}_{<0}^d$ in $\mathbb{R}^d$. -/
def negOrthant (d : ℕ) : Set (Token d) := {x : Token d | ∀ c : Fin d, x.ofLp c < 0}

/-- Membership characterization for `negOrthant d`. -/
@[simp] theorem mem_negOrthant_iff {d : ℕ} {x : Token d} :
    x ∈ negOrthant d ↔ ∀ c : Fin d, x.ofLp c < 0 := Iff.rfl

/-- The open hypercube $(0, R)^d$ in $\mathbb{R}^d$. -/
def openHypercube (d : ℕ) (R : ℝ) : Set (Token d) :=
  {x : Token d | ∀ c : Fin d, 0 < x.ofLp c ∧ x.ofLp c < R}

/-- Membership characterization for `openHypercube d R`. -/
@[simp] theorem mem_openHypercube_iff {d : ℕ} {R : ℝ} {x : Token d} :
    x ∈ openHypercube d R ↔ ∀ c : Fin d, 0 < x.ofLp c ∧ x.ofLp c < R := Iff.rfl

/-- The closed hypercube $[a_1, a_2]^d$ in $\mathbb{R}^d$. -/
def closedHypercube (d : ℕ) (a₁ a₂ : ℝ) : Set (Token d) :=
  {x : Token d | ∀ c : Fin d, a₁ ≤ x.ofLp c ∧ x.ofLp c ≤ a₂}

/-- Membership characterization for `closedHypercube d a₁ a₂`. -/
@[simp] theorem mem_closedHypercube_iff {d : ℕ} {a₁ a₂ : ℝ} {x : Token d} :
    x ∈ closedHypercube d a₁ a₂ ↔ ∀ c : Fin d, a₁ ≤ x.ofLp c ∧ x.ofLp c ≤ a₂ := Iff.rfl

/-- The upper corner set $\{x \in \mathbb{R}^d : x_c > a_2 \text{ for all } c\}$. -/
def upperCornerSet (d : ℕ) (a₂ : ℝ) : Set (Token d) :=
  {x : Token d | ∀ c : Fin d, a₂ < x.ofLp c}

/-- Membership characterization for `upperCornerSet d a₂`. -/
@[simp] theorem mem_upperCornerSet_iff {d : ℕ} {a₂ : ℝ} {x : Token d} :
    x ∈ upperCornerSet d a₂ ↔ ∀ c : Fin d, a₂ < x.ofLp c := Iff.rfl

/-- The all-ones vector $1_d \in \mathbb{R}^d$. -/
noncomputable def onesVec (d : ℕ) : Token d := WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))

/-- Every coordinate of `onesVec d` equals `1`. -/
@[simp] theorem ofLp_onesVec {d : ℕ} (c : Fin d) : (onesVec d).ofLp c = 1 := rfl

/-- The Euclidean hypersphere $S_R = \{x \in \mathbb{R}^d : \|x\|_2 = R\}$. -/
def hypersphere (d : ℕ) (R : ℝ) : Set (Token d) := {x : Token d | ‖x‖ = R}

/-- Membership characterization for `hypersphere d R`. -/
@[simp] theorem mem_hypersphere_iff {d : ℕ} {R : ℝ} {x : Token d} :
    x ∈ hypersphere d R ↔ ‖x‖ = R := Iff.rfl

/-! ### Shared Algebraic and Geometric Helpers -/

private lemma smul_convex_step {E : Type*} [AddCommGroup E] [Module ℝ E]
    (γ : ℝ) (k : ℕ) (x₀ y : E) :
    (1 - γ) • ((1 - γ) ^ k • x₀ + (1 - (1 - γ) ^ k) • y) + γ • y =
      (1 - γ) ^ (k + 1) • x₀ + (1 - (1 - γ) ^ (k + 1)) • y := by
  rw [smul_add, smul_smul, smul_smul, add_assoc, ← add_smul]
  congr 2 <;> [rw [← pow_succ']; ring]

private lemma tendsto_convex_traj {d n : ℕ} {γ : ℝ} (hγ : γ ∈ Set.Ioc (0 : ℝ) 1)
    {X : ℕ → TokenSeq d n} {X₀ eq : TokenSeq d n}
    (hX : ∀ k : ℕ, ∀ i : Fin n, X k i = (1 - γ) ^ k • X₀ i + (1 - (1 - γ) ^ k) • eq i) :
    Filter.Tendsto X Filter.atTop (nhds eq) := by
  have hpow : Filter.Tendsto (fun k : ℕ ↦ (1 - γ) ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hγ.2) (sub_lt_self 1 hγ.1)
  rw [tendsto_pi_nhds]; intro i
  have hlim : Filter.Tendsto (fun k : ℕ ↦ (1 - γ) ^ k • X₀ i + (1 - (1 - γ) ^ k) • eq i)
      Filter.atTop (nhds (eq i)) := by
    have h1 := (hpow.smul (tendsto_const_nhds (x := X₀ i))).add
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).smul (tendsto_const_nhds (x := eq i)))
    simpa using h1
  exact hlim.congr (fun k ↦ (hX k i).symm)

private lemma inner_token_eq_sum {d : ℕ} (x y : Token d) :
    ⟪x, y⟫ = ∑ c : Fin d, x.ofLp c * y.ofLp c := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm]

private lemma inner_pos_lt_of_coord_lt {d : ℕ} [NeZero d] {ξ : ℝ} (hξ : 0 < ξ)
    {x y z : Token d} (hx : x ∈ posOrthant d) (hyz : ∀ c : Fin d, y.ofLp c < z.ofLp c) :
    ⟪matVec (ξ • (1 : Matrix (Fin d) (Fin d) ℝ)) x, y⟫ <
      ⟪matVec (ξ • (1 : Matrix (Fin d) (Fin d) ℝ)) x, z⟫ := by
  rw [inner_matVec_smul_one, inner_matVec_smul_one]
  refine mul_lt_mul_of_pos_left ?_ hξ
  rw [inner_token_eq_sum, inner_token_eq_sum]
  exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun c _ ↦
    mul_lt_mul_of_pos_left (hyz c) (mem_posOrthant_iff.mp hx c)

private lemma inner_neg_pos_lt_self {d : ℕ} [NeZero d] {ξ : ℝ} (hξ : 0 < ξ)
    {x y : Token d} (hx : x ∈ negOrthant d) (hy : y ∈ posOrthant d) :
    ⟪matVec (ξ • (1 : Matrix (Fin d) (Fin d) ℝ)) x, y⟫ <
      ⟪matVec (ξ • (1 : Matrix (Fin d) (Fin d) ℝ)) x, x⟫ := by
  rw [inner_matVec_smul_one, inner_matVec_smul_one]
  refine mul_lt_mul_of_pos_left ?_ hξ
  rw [inner_token_eq_sum, inner_token_eq_sum]
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun c _ ↦ ?_
  have hxc : x.ofLp c < 0 := mem_negOrthant_iff.mp hx c
  exact lt_trans (mul_neg_of_neg_of_pos hxc (mem_posOrthant_iff.mp hy c))
    (mul_self_pos.mpr hxc.ne)

private lemma inner_lt_self_of_norm_eq {d : ℕ} {ξ : ℝ} (hξ : 0 < ξ)
    {x y : Token d} (hnorm : ‖x‖ = ‖y‖) (hne : x ≠ y) :
    ⟪matVec (ξ • (1 : Matrix (Fin d) (Fin d) ℝ)) x, y⟫ <
      ⟪matVec (ξ • (1 : Matrix (Fin d) (Fin d) ℝ)) x, x⟫ := by
  rw [inner_matVec_smul_one, inner_matVec_smul_one]
  refine mul_lt_mul_of_pos_left ?_ hξ
  have hsq : 2 * (⟪x, x⟫ - ⟪x, y⟫) = ‖x - y‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_self_eq_norm_sq, hnorm]; ring
  have hpos : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  linarith

/-! ### Rank-One Score Matrix Asymptotics -/

/-- Two-cluster asymptotic equilibrium for the rank-one score matrix $A = v v^\top$: tokens
with $\langle v, (X_0)_i \rangle > 0$ map to $(X_0)_M$, and tokens with
$\langle v, (X_0)_i \rangle < 0$ map to $(X_0)_m$. -/
noncomputable def rankOneEquilibrium {d n : ℕ} (X₀ : TokenSeq d n) (v : Token d)
    (m M : Fin n) : TokenSeq d n :=
  fun i ↦ if 0 < ⟪v, X₀ i⟫ then X₀ M else X₀ m

/-- Every token in `rankOneEquilibrium X₀ v m M` equals either `X₀ m` or `X₀ M`. -/
theorem rankOneEquilibrium_mem_pair {d n : ℕ} (X₀ : TokenSeq d n) (v : Token d)
    (m M : Fin n) (i : Fin n) :
    rankOneEquilibrium X₀ v m M i = X₀ m ∨ rankOneEquilibrium X₀ v m M i = X₀ M := by
  by_cases h : 0 < ⟪v, X₀ i⟫ <;> [right; left] <;> simp [rankOneEquilibrium, h]

/-- The cluster sizes of tokens equal to `X₀ m` and not equal to `X₀ m` in
`rankOneEquilibrium X₀ v m M` sum to `n`. -/
theorem rankOneEquilibrium_cluster_card_add {d n : ℕ} (X₀ : TokenSeq d n) (v : Token d)
    (m M : Fin n) :
    (Finset.univ.filter fun i ↦ rankOneEquilibrium X₀ v m M i = X₀ m).card +
      (Finset.univ.filter fun i ↦ rankOneEquilibrium X₀ v m M i ≠ X₀ m).card = n := by
  have hcard := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (p := fun i ↦ rankOneEquilibrium X₀ v m M i = X₀ m)
  simpa using hcard

private lemma pos_M_of_pos {d n : ℕ} {X₀ : TokenSeq d n} {v : Token d} {M : Fin n}
    (hM : ∀ j : Fin n, j ≠ M → ⟪v, X₀ j⟫ < ⟪v, X₀ M⟫) {i : Fin n} (hi : 0 < ⟪v, X₀ i⟫) :
    0 < ⟪v, X₀ M⟫ := if hiM : i = M then hiM ▸ hi else lt_trans hi (hM i hiM)

private lemma neg_m_of_neg {d n : ℕ} {X₀ : TokenSeq d n} {v : Token d} {m : Fin n}
    (hm : ∀ j : Fin n, j ≠ m → ⟪v, X₀ m⟫ < ⟪v, X₀ j⟫) {i : Fin n} (hi : ⟪v, X₀ i⟫ < 0) :
    ⟪v, X₀ m⟫ < 0 := if him : i = m then him ▸ hi else lt_trans (hm i him) hi

private lemma hardmaxCluster_rankOne_of_convex {d n : ℕ} {X₀ X : TokenSeq d n} {v : Token d}
    {m M : Fin n} {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (hnonzero : ∀ i : Fin n, ⟪v, X₀ i⟫ ≠ 0)
    (hM : ∀ j : Fin n, j ≠ M → ⟪v, X₀ j⟫ < ⟪v, X₀ M⟫)
    (hm : ∀ j : Fin n, j ≠ m → ⟪v, X₀ m⟫ < ⟪v, X₀ j⟫)
    (hX : ∀ j : Fin n, X j = α • X₀ j + (1 - α) • rankOneEquilibrium X₀ v m M j)
    (i : Fin n) :
    hardmaxCluster X (rankOneMat v v) i = if 0 < ⟪v, X₀ i⟫ then {M} else {m} := by
  have hinner : ∀ j : Fin n,
      ⟪v, X j⟫ = α * ⟪v, X₀ j⟫ + (1 - α) * ⟪v, rankOneEquilibrium X₀ v m M j⟫ :=
    fun j ↦ by rw [hX j, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hα0 : 0 < α := hα.1
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
  split_ifs with hi
  · have hMpos := pos_M_of_pos hM hi
    have hXipos : 0 < ⟪v, X i⟫ := by
      have heq : rankOneEquilibrium X₀ v m M i = X₀ M := by simp [rankOneEquilibrium, hi]
      rw [hinner i, heq]; nlinarith
    have hXM : ⟪v, X M⟫ = ⟪v, X₀ M⟫ := by
      have heqM : rankOneEquilibrium X₀ v m M M = X₀ M := by simp [rankOneEquilibrium, hMpos]
      rw [hinner M, heqM]; ring
    rw [hardmaxCluster_eq_singleton_iff]; intro ℓ hℓ
    rw [inner_matVec_rankOneMat, inner_matVec_rankOneMat]
    refine mul_lt_mul_of_pos_left ?_ hXipos
    rw [hXM, hinner ℓ]
    have hℓM := hM ℓ hℓ
    have hle : ⟪v, rankOneEquilibrium X₀ v m M ℓ⟫ ≤ ⟪v, X₀ M⟫ := by
      by_cases hℓpos : 0 < ⟪v, X₀ ℓ⟫
      · simp [rankOneEquilibrium, hℓpos]
      · simp only [rankOneEquilibrium, hℓpos, ↓reduceIte]
        exact le_of_lt (lt_trans
          (neg_m_of_neg hm (lt_of_le_of_ne (not_lt.mp hℓpos) (hnonzero ℓ))) hMpos)
    nlinarith
  · have hi_lt : ⟪v, X₀ i⟫ < 0 := lt_of_le_of_ne (not_lt.mp hi) (hnonzero i)
    have hmneg := neg_m_of_neg hm hi_lt
    have hXineg : ⟪v, X i⟫ < 0 := by
      have heq : rankOneEquilibrium X₀ v m M i = X₀ m := by simp [rankOneEquilibrium, hi]
      rw [hinner i, heq]; nlinarith
    have hXm : ⟪v, X m⟫ = ⟪v, X₀ m⟫ := by
      have heqm : rankOneEquilibrium X₀ v m M m = X₀ m := by
        simp [rankOneEquilibrium, not_lt.mpr hmneg.le]
      rw [hinner m, heqm]; ring
    rw [hardmaxCluster_eq_singleton_iff]; intro ℓ hℓ
    rw [inner_matVec_rankOneMat, inner_matVec_rankOneMat]
    refine mul_lt_mul_of_neg_left ?_ hXineg
    rw [hXm, hinner ℓ]
    have hmℓ := hm ℓ hℓ
    have hle : ⟪v, X₀ m⟫ ≤ ⟪v, rankOneEquilibrium X₀ v m M ℓ⟫ := by
      by_cases hℓpos : 0 < ⟪v, X₀ ℓ⟫
      · simp only [rankOneEquilibrium, hℓpos, ↓reduceIte]
        exact le_of_lt (lt_trans hmneg (pos_M_of_pos hM hℓpos))
      · simp [rankOneEquilibrium, hℓpos]
    nlinarith

private lemma evalHardmax_rankOne_fixed {d n : ℕ} {X₀ : TokenSeq d n} {v : Token d} {m M : Fin n}
    (hnonzero : ∀ i : Fin n, ⟪v, X₀ i⟫ ≠ 0)
    (hM : ∀ j : Fin n, j ≠ M → ⟪v, X₀ j⟫ < ⟪v, X₀ M⟫)
    (hm : ∀ j : Fin n, j ≠ m → ⟪v, X₀ m⟫ < ⟪v, X₀ j⟫) :
    (standardHardmaxSA 1 (rankOneMat v v)).evalHardmax (rankOneEquilibrium X₀ v m M) =
      rankOneEquilibrium X₀ v m M := by
  ext i : 1
  by_cases hi : 0 < ⟪v, X₀ i⟫
  · have heqi : rankOneEquilibrium X₀ v m M i = X₀ M := by simp [rankOneEquilibrium, hi]
    have hMpos := pos_M_of_pos hM hi
    have hcl : ∀ ℓ ∈ hardmaxCluster (rankOneEquilibrium X₀ v m M) (rankOneMat v v) i,
        rankOneEquilibrium X₀ v m M ℓ = X₀ M := by
      intro ℓ hℓ
      by_cases hℓpos : 0 < ⟪v, X₀ ℓ⟫
      · simp [rankOneEquilibrium, hℓpos]
      · exfalso
        have hmneg := neg_m_of_neg hm (lt_of_le_of_ne (not_lt.mp hℓpos) (hnonzero ℓ))
        have hle := mem_hardmaxCluster_iff.mp hℓ M
        rw [inner_matVec_rankOneMat, inner_matVec_rankOneMat, heqi] at hle
        simp only [rankOneEquilibrium, hℓpos, ↓reduceIte, hMpos] at hle
        nlinarith
    rw [standardHardmaxSA_evalHardmax_of_forall_mem 1 (rankOneMat v v) _ i (X₀ M) hcl, heqi]; simp
  · have heqi : rankOneEquilibrium X₀ v m M i = X₀ m := by simp [rankOneEquilibrium, hi]
    have hmneg := neg_m_of_neg hm (lt_of_le_of_ne (not_lt.mp hi) (hnonzero i))
    have hcl : ∀ ℓ ∈ hardmaxCluster (rankOneEquilibrium X₀ v m M) (rankOneMat v v) i,
        rankOneEquilibrium X₀ v m M ℓ = X₀ m := by
      intro ℓ hℓ
      by_cases hℓpos : 0 < ⟪v, X₀ ℓ⟫
      · exfalso
        have hMpos := pos_M_of_pos hM hℓpos
        have hle := mem_hardmaxCluster_iff.mp hℓ m
        rw [inner_matVec_rankOneMat, inner_matVec_rankOneMat, heqi] at hle
        simp only [rankOneEquilibrium, hℓpos, ↓reduceIte, not_lt.mpr hmneg.le] at hle
        nlinarith
      · simp [rankOneEquilibrium, hℓpos]
    rw [standardHardmaxSA_evalHardmax_of_forall_mem 1 (rankOneMat v v) _ i (X₀ m) hcl, heqi]; simp

/-- For $\gamma = 1$ and $A = v v^\top$, the hardmax self-attention dynamics reach the
two-cluster equilibrium `rankOneEquilibrium X₀ v m M` in one step and remain there for all
$k \ge 1$. -/
theorem hardmaxDynamics_rankOne_one_of_gamma_eq_one {d n : ℕ} {X₀ : TokenSeq d n} {v : Token d}
    {m M : Fin n} (hnonzero : ∀ i : Fin n, ⟪v, X₀ i⟫ ≠ 0)
    (hM : ∀ j : Fin n, j ≠ M → ⟪v, X₀ j⟫ < ⟪v, X₀ M⟫)
    (hm : ∀ j : Fin n, j ≠ m → ⟪v, X₀ m⟫ < ⟪v, X₀ j⟫) {k : ℕ} (hk : 1 ≤ k) :
    hardmaxDynamics (standardHardmaxSA 1 (rankOneMat v v)) X₀ k =
      rankOneEquilibrium X₀ v m M := by
  cases k with
  | zero => omega
  | succ k =>
    clear hk
    induction k with
    | zero =>
      ext i : 1
      have hcl := hardmaxCluster_rankOne_of_convex (X₀ := X₀) (X := X₀) (v := v)
        (m := m) (M := M) (α := 1) ⟨zero_lt_one, le_rfl⟩ hnonzero hM hm (fun _ ↦ by simp) i
      rw [hardmaxDynamics_succ, hardmaxDynamics_zero]
      by_cases hi : 0 < ⟪v, X₀ i⟫
      · have hcl' : hardmaxCluster X₀ (rankOneMat v v) i = {M} := by rw [hcl]; split_ifs; rfl
        rw [standardHardmaxSA_evalHardmax_of_singleton 1 (rankOneMat v v) X₀ hcl']
        simp [rankOneEquilibrium, hi]
      · have hcl' : hardmaxCluster X₀ (rankOneMat v v) i = {m} := by rw [hcl]; split_ifs; rfl
        rw [standardHardmaxSA_evalHardmax_of_singleton 1 (rankOneMat v v) X₀ hcl']
        simp [rankOneEquilibrium, hi]
    | succ k ih => rw [hardmaxDynamics_succ, ih]; exact evalHardmax_rankOne_fixed hnonzero hM hm

/-- Exact closed-form trajectory of the hardmax self-attention dynamics for $A = v v^\top$ and
$\gamma \in (0, 1]$. -/
theorem hardmaxDynamics_rankOne_eq {d n : ℕ} {X₀ : TokenSeq d n} {v : Token d} {m M : Fin n}
    {γ : ℝ} (hnonzero : ∀ i : Fin n, ⟪v, X₀ i⟫ ≠ 0)
    (hM : ∀ j : Fin n, j ≠ M → ⟪v, X₀ j⟫ < ⟪v, X₀ M⟫)
    (hm : ∀ j : Fin n, j ≠ m → ⟪v, X₀ m⟫ < ⟪v, X₀ j⟫)
    (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) (k : ℕ) (i : Fin n) :
    hardmaxDynamics (standardHardmaxSA γ (rankOneMat v v)) X₀ k i =
      (1 - γ) ^ k • X₀ i + (1 - (1 - γ) ^ k) • rankOneEquilibrium X₀ v m M i := by
  by_cases hγ1 : γ = 1
  · subst hγ1
    cases k with
    | zero => simp
    | succ k =>
      rw [hardmaxDynamics_rankOne_one_of_gamma_eq_one hnonzero hM hm (Nat.succ_pos k)]; simp
  · have h1γpos : 0 < 1 - γ := sub_pos.mpr (lt_of_le_of_ne hγ.2 hγ1)
    have h1γle : 1 - γ ≤ 1 := sub_le_self 1 hγ.1.le
    induction k generalizing i with
    | zero => simp
    | succ k ih =>
      have hα : (1 - γ) ^ k ∈ Set.Ioc (0 : ℝ) 1 := ⟨pow_pos h1γpos k, pow_le_one₀ h1γpos.le h1γle⟩
      have hcl := hardmaxCluster_rankOne_of_convex hα hnonzero hM hm ih i
      rw [hardmaxDynamics_succ]
      by_cases hi : 0 < ⟪v, X₀ i⟫
      · have hcl' : hardmaxCluster (hardmaxDynamics (standardHardmaxSA γ (rankOneMat v v)) X₀ k)
            (rankOneMat v v) i = {M} := by rw [hcl]; split_ifs; rfl
        rw [standardHardmaxSA_evalHardmax_of_singleton γ (rankOneMat v v) _ hcl']
        have hXM : hardmaxDynamics (standardHardmaxSA γ (rankOneMat v v)) X₀ k M = X₀ M := by
          rw [ih M]; simp [rankOneEquilibrium, pos_M_of_pos hM hi, ← add_smul]
        rw [hXM, ih i, (by simp [rankOneEquilibrium, hi] :
          rankOneEquilibrium X₀ v m M i = X₀ M)]
        exact smul_convex_step γ k (X₀ i) (X₀ M)
      · have hcl' : hardmaxCluster (hardmaxDynamics (standardHardmaxSA γ (rankOneMat v v)) X₀ k)
            (rankOneMat v v) i = {m} := by rw [hcl]; split_ifs; rfl
        rw [standardHardmaxSA_evalHardmax_of_singleton γ (rankOneMat v v) _ hcl']
        have hXm : hardmaxDynamics (standardHardmaxSA γ (rankOneMat v v)) X₀ k m = X₀ m := by
          have hineg := lt_of_le_of_ne (not_lt.mp hi) (hnonzero i)
          rw [ih m]; simp [rankOneEquilibrium, not_lt.mpr (neg_m_of_neg hm hineg).le, ← add_smul]
        rw [hXm, ih i, (by simp [rankOneEquilibrium, hi] :
          rankOneEquilibrium X₀ v m M i = X₀ m)]
        exact smul_convex_step γ k (X₀ i) (X₀ m)

/-- When $X_0(m) \neq X_0(M)$, the numbers of tokens equal to $X_0(m)$ and equal to $X_0(M)$ in
`rankOneEquilibrium X₀ v m M` sum to `n`. -/
theorem rankOneEquilibrium_cluster_card_eq_add {d n : ℕ} {X₀ : TokenSeq d n} {v : Token d}
    {m M : Fin n} (hmM : X₀ m ≠ X₀ M) :
    (Finset.univ.filter fun i ↦ rankOneEquilibrium X₀ v m M i = X₀ m).card +
      (Finset.univ.filter fun i ↦ rankOneEquilibrium X₀ v m M i = X₀ M).card = n := by
  have hfilt : (Finset.univ.filter fun i ↦ rankOneEquilibrium X₀ v m M i = X₀ M) =
      Finset.univ.filter fun i ↦ rankOneEquilibrium X₀ v m M i ≠ X₀ m := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases rankOneEquilibrium_mem_pair X₀ v m M i with h | h
    · simp [h, hmM]
    · simp [h, hmM.symm]
  rw [hfilt]
  exact rankOneEquilibrium_cluster_card_add X₀ v m M

/-- Under the rank-one score matrix $A = v v^\top$, `rankOneEquilibrium X₀ v m M` is an
equilibrium (fixed point) of `standardHardmaxSA γ (rankOneMat v v)` for every
$\gamma \in \mathbb{R}$. -/
theorem evalHardmax_rankOneEquilibrium_eq {d n : ℕ} {X₀ : TokenSeq d n} {v : Token d}
    {m M : Fin n} (γ : ℝ) (hnonzero : ∀ i : Fin n, ⟪v, X₀ i⟫ ≠ 0)
    (hM : ∀ j : Fin n, j ≠ M → ⟪v, X₀ j⟫ < ⟪v, X₀ M⟫)
    (hm : ∀ j : Fin n, j ≠ m → ⟪v, X₀ m⟫ < ⟪v, X₀ j⟫) :
    (standardHardmaxSA γ (rankOneMat v v)).evalHardmax (rankOneEquilibrium X₀ v m M) =
      rankOneEquilibrium X₀ v m M := by
  have h1 := evalHardmax_rankOne_fixed hnonzero hM hm
  ext i : 1
  have hmean : hardmaxMean (rankOneEquilibrium X₀ v m M) (rankOneMat v v) i =
      rankOneEquilibrium X₀ v m M i := by
    have hi := congrFun h1 i
    simpa [SALayer.evalHardmax_apply, standardHardmaxSA] using hi
  simp only [SALayer.evalHardmax_apply, standardHardmaxSA, matVec_smul, matVec_one, hmean,
    ← add_smul, sub_add_cancel, one_smul]

/-- Under $A = v v^\top$, the discrete-time hardmax dynamics initialized at
`rankOneEquilibrium X₀ v m M` remain fixed for all steps $k \in \mathbb{N}$. -/
theorem hardmaxDynamics_rankOneEquilibrium_eq {d n : ℕ} {X₀ : TokenSeq d n} {v : Token d}
    {m M : Fin n} (γ : ℝ) (hnonzero : ∀ i : Fin n, ⟪v, X₀ i⟫ ≠ 0)
    (hM : ∀ j : Fin n, j ≠ M → ⟪v, X₀ j⟫ < ⟪v, X₀ M⟫)
    (hm : ∀ j : Fin n, j ≠ m → ⟪v, X₀ m⟫ < ⟪v, X₀ j⟫) (k : ℕ) :
    hardmaxDynamics (standardHardmaxSA γ (rankOneMat v v)) (rankOneEquilibrium X₀ v m M) k =
      rankOneEquilibrium X₀ v m M := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [hardmaxDynamics_succ, ih]
    exact evalHardmax_rankOneEquilibrium_eq γ hnonzero hM hm

/-- Under the rank-one score matrix $A = v v^\top$ and $\gamma \in (0, 1]$, the hardmax
self-attention dynamics converge to `rankOneEquilibrium X₀ v m M`. -/
theorem tendsto_hardmaxDynamics_rankOne {d n : ℕ} {X₀ : TokenSeq d n} {v : Token d} {m M : Fin n}
    {γ : ℝ} (hnonzero : ∀ i : Fin n, ⟪v, X₀ i⟫ ≠ 0)
    (hM : ∀ j : Fin n, j ≠ M → ⟪v, X₀ j⟫ < ⟪v, X₀ M⟫)
    (hm : ∀ j : Fin n, j ≠ m → ⟪v, X₀ m⟫ < ⟪v, X₀ j⟫)
    (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) :
    Filter.Tendsto (hardmaxDynamics (standardHardmaxSA γ (rankOneMat v v)) X₀) Filter.atTop
      (nhds (rankOneEquilibrium X₀ v m M)) :=
  tendsto_convex_traj hγ (hardmaxDynamics_rankOne_eq hnonzero hM hm hγ)

/-- Rank-one hardmax self-attention asymptotics under $A = v v^\top$ and $\gamma \in (0, 1]$:
when $\langle v, (X_0)_i \rangle \neq 0$ for all $i$, with unique positive maximizer $M$
($\langle v, (X_0)_M \rangle > 0$) and unique negative minimizer $m$
($\langle v, (X_0)_m \rangle < 0$), the tokens $(X_0)_m$ and $(X_0)_M$ are distinct, the
dynamics converge to the fixed point `rankOneEquilibrium X₀ v m M` consisting of strictly positive
counts of $(X_0)_m$ and $(X_0)_M$ summing to $n$, and for $\gamma = 1$ convergence holds in one
step. -/
theorem lemma_rank1_asymptotics {d n : ℕ} {X₀ : TokenSeq d n} {v : Token d} {m M : Fin n}
    {γ : ℝ} (hnonzero : ∀ i : Fin n, ⟪v, X₀ i⟫ ≠ 0)
    (hMpos : 0 < ⟪v, X₀ M⟫) (hmneg : ⟪v, X₀ m⟫ < 0)
    (hM : ∀ j : Fin n, j ≠ M → ⟪v, X₀ j⟫ < ⟪v, X₀ M⟫)
    (hm : ∀ j : Fin n, j ≠ m → ⟪v, X₀ m⟫ < ⟪v, X₀ j⟫)
    (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) :
    let eq := rankOneEquilibrium X₀ v m M
    X₀ m ≠ X₀ M ∧
    Filter.Tendsto (hardmaxDynamics (standardHardmaxSA γ (rankOneMat v v)) X₀)
      Filter.atTop (nhds eq) ∧
    (standardHardmaxSA γ (rankOneMat v v)).evalHardmax eq = eq ∧
    0 < (Finset.univ.filter fun i ↦ eq i = X₀ m).card ∧
    0 < (Finset.univ.filter fun i ↦ eq i = X₀ M).card ∧
    (Finset.univ.filter fun i ↦ eq i = X₀ m).card +
      (Finset.univ.filter fun i ↦ eq i = X₀ M).card = n ∧
    (γ = 1 → ∀ k : ℕ, 1 ≤ k →
      hardmaxDynamics (standardHardmaxSA γ (rankOneMat v v)) X₀ k = eq) := by
  dsimp only
  have hmM : X₀ m ≠ X₀ M := fun h ↦ by
    have hinner : ⟪v, X₀ m⟫ = ⟪v, X₀ M⟫ := by rw [h]
    linarith
  refine ⟨hmM, tendsto_hardmaxDynamics_rankOne hnonzero hM hm hγ,
    evalHardmax_rankOneEquilibrium_eq γ hnonzero hM hm, ?_, ?_,
    rankOneEquilibrium_cluster_card_eq_add hmM, fun hγ1 k hk ↦ ?_⟩
  · exact Finset.card_pos.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, by
      simp [rankOneEquilibrium, not_lt.mpr hmneg.le]⟩⟩
  · exact Finset.card_pos.mpr ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_univ M, by
      simp [rankOneEquilibrium, hMpos]⟩⟩
  · subst hγ1
    exact hardmaxDynamics_rankOne_one_of_gamma_eq_one hnonzero hM hm hk

/-! ### Full Clustering for Scalar Score Matrix $A = \xi I_d$ -/

/-- If `X i ∈ openHypercube d R` for `i ≠ iStar` and `X iStar = R • onesVec d` with `R > 0`,
then every token selects `{iStar}` under hardmax attention with $A = \xi I_d$ ($\xi > 0$). -/
theorem hardmaxCluster_scalar_eq_singleton_of_openHypercube {d n : ℕ} [NeZero d] {ξ R : ℝ}
    {X : TokenSeq d n} {iStar : Fin n} (hξ : 0 < ξ) (hR : 0 < R)
    (hBox : ∀ i : Fin n, i ≠ iStar → X i ∈ openHypercube d R)
    (hLeader : X iStar = R • onesVec d) (i : Fin n) :
    hardmaxCluster X (ξ • (1 : Matrix (Fin d) (Fin d) ℝ)) i = {iStar} := by
  rw [hardmaxCluster_eq_singleton_iff]; intro ℓ hℓ
  have hxi : X i ∈ posOrthant d := by
    by_cases hi : i = iStar
    · subst hi; rw [hLeader, mem_posOrthant_iff]; intro c; simp [hR]
    · exact mem_posOrthant_iff.mpr fun c ↦ ((mem_openHypercube_iff.mp (hBox i hi)) c).1
  refine inner_pos_lt_of_coord_lt hξ hxi fun c ↦ ?_
  rw [hLeader, PiLp.smul_apply, ofLp_onesVec, smul_eq_mul, mul_one]
  exact ((mem_openHypercube_iff.mp (hBox ℓ hℓ)) c).2

/-- For $\gamma = 1$, $A = \xi I_d$ ($\xi > 0$), and an initial configuration in
`openHypercube d R` with unique leader `R • onesVec d` at `iStar`, all tokens collapse to
`X₀ iStar` in a single step. -/
theorem hardmaxDynamics_fullConc_of_gamma_eq_one {d n : ℕ} [NeZero d] {ξ R : ℝ}
    {X₀ : TokenSeq d n} {iStar : Fin n} (hξ : 0 < ξ) (hR : 0 < R)
    (hBox : ∀ i : Fin n, i ≠ iStar → X₀ i ∈ openHypercube d R)
    (hLeader : X₀ iStar = R • onesVec d) :
    hardmaxDynamics (standardHardmaxSA 1 (ξ • (1 : Matrix (Fin d) (Fin d) ℝ))) X₀ 1 =
      fun _ : Fin n ↦ X₀ iStar := by
  ext i : 1
  have hcl := hardmaxCluster_scalar_eq_singleton_of_openHypercube hξ hR hBox hLeader i
  rw [hardmaxDynamics_succ, hardmaxDynamics_zero,
    standardHardmaxSA_evalHardmax_of_singleton 1 (ξ • 1) X₀ hcl]; simp

/-- Exact closed-form trajectory for full clustering with $A = \xi I_d$ ($\xi > 0$) and
$\gamma \in (0, 1]$. -/
theorem hardmaxDynamics_fullConc_eq {d n : ℕ} [NeZero d] {ξ R γ : ℝ}
    {X₀ : TokenSeq d n} {iStar : Fin n} (hξ : 0 < ξ) (hR : 0 < R) (hγ : γ ∈ Set.Ioc (0 : ℝ) 1)
    (hBox : ∀ i : Fin n, i ≠ iStar → X₀ i ∈ openHypercube d R)
    (hLeader : X₀ iStar = R • onesVec d) (k : ℕ) (i : Fin n) :
    hardmaxDynamics (standardHardmaxSA γ (ξ • (1 : Matrix (Fin d) (Fin d) ℝ))) X₀ k i =
      (1 - γ) ^ k • X₀ i + (1 - (1 - γ) ^ k) • X₀ iStar := by
  by_cases hγ1 : γ = 1
  · subst hγ1
    induction k generalizing i with
    | zero => simp
    | succ k ih =>
      cases k with
      | zero => rw [hardmaxDynamics_fullConc_of_gamma_eq_one hξ hR hBox hLeader]; simp
      | succ k =>
        rw [hardmaxDynamics_succ]
        have hcl : ∀ ℓ ∈ hardmaxCluster
            (hardmaxDynamics (standardHardmaxSA 1 (ξ • 1)) X₀ (k + 1)) (ξ • 1) i,
            hardmaxDynamics (standardHardmaxSA 1 (ξ • 1)) X₀ (k + 1) ℓ = X₀ iStar :=
          fun ℓ _ ↦ by rw [ih ℓ]; simp
        rw [standardHardmaxSA_evalHardmax_of_forall_mem 1 (ξ • 1) _ i (X₀ iStar) hcl]; simp
  · have h1γpos : 0 < 1 - γ := sub_pos.mpr (lt_of_le_of_ne hγ.2 hγ1)
    have h1γle : 1 - γ ≤ 1 := sub_le_self 1 hγ.1.le
    induction k generalizing i with
    | zero => simp
    | succ k ih =>
      have hαpos : 0 < (1 - γ) ^ k := pow_pos h1γpos k
      have hαle : (1 - γ) ^ k ≤ 1 := pow_le_one₀ h1γpos.le h1γle
      have hBoxk : ∀ j : Fin n, j ≠ iStar →
          hardmaxDynamics (standardHardmaxSA γ (ξ • 1)) X₀ k j ∈ openHypercube d R := by
        intro j hj; rw [ih j, mem_openHypercube_iff]; intro c
        have hxc := (mem_openHypercube_iff.mp (hBox j hj)) c
        have hLc : (X₀ iStar).ofLp c = R := by
          rw [hLeader, PiLp.smul_apply, ofLp_onesVec, smul_eq_mul, mul_one]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hLc]
        constructor <;> nlinarith
      have hLeaderk : hardmaxDynamics (standardHardmaxSA γ (ξ • 1)) X₀ k iStar = R • onesVec d := by
        rw [ih iStar, ← add_smul, add_sub_cancel, one_smul, hLeader]
      have hcl := hardmaxCluster_scalar_eq_singleton_of_openHypercube hξ hR hBoxk hLeaderk i
      rw [hardmaxDynamics_succ, standardHardmaxSA_evalHardmax_of_singleton γ (ξ • 1) _ hcl,
        hLeaderk, ← hLeader, ih i]
      exact smul_convex_step γ k (X₀ i) (X₀ iStar)

/-- Full clustering convergence for $A = \xi I_d$ ($\xi > 0$) and $\gamma \in (0, 1]$: all
tokens converge to the constant sequence equal to `X₀ iStar`. -/
theorem tendsto_hardmaxDynamics_fullConc {d n : ℕ} [NeZero d] {ξ R γ : ℝ}
    {X₀ : TokenSeq d n} {iStar : Fin n} (hξ : 0 < ξ) (hR : 0 < R) (hγ : γ ∈ Set.Ioc (0 : ℝ) 1)
    (hBox : ∀ i : Fin n, i ≠ iStar → X₀ i ∈ openHypercube d R)
    (hLeader : X₀ iStar = R • onesVec d) :
    Filter.Tendsto (hardmaxDynamics (standardHardmaxSA γ (ξ • (1 : Matrix (Fin d) (Fin d) ℝ))) X₀)
      Filter.atTop (nhds (fun _ : Fin n ↦ X₀ iStar)) :=
  tendsto_convex_traj hγ (hardmaxDynamics_fullConc_eq hξ hR hγ hBox hLeader)

/-! ### No Clustering on the Hypersphere $S_R$ -/

/-- On the hypersphere $S_R$, pairwise distinct tokens satisfy $\mathcal{C}_i(X_0, \xi I_d) = \{i\}$
for every $i$ when $\xi > 0$. -/
theorem hardmaxCluster_scalar_eq_singleton_self_of_hypersphere {d n : ℕ} {ξ R : ℝ}
    {X₀ : TokenSeq d n} (hξ : 0 < ξ) (hInj : Function.Injective X₀)
    (hSphere : ∀ i : Fin n, X₀ i ∈ hypersphere d R) (i : Fin n) :
    hardmaxCluster X₀ (ξ • (1 : Matrix (Fin d) (Fin d) ℝ)) i = {i} := by
  rw [hardmaxCluster_eq_singleton_iff]; intro ℓ hℓ
  have hnorm : ‖X₀ i‖ = ‖X₀ ℓ‖ :=
    (mem_hypersphere_iff.mp (hSphere i)).trans (mem_hypersphere_iff.mp (hSphere ℓ)).symm
  exact inner_lt_self_of_norm_eq hξ hnorm (fun heq ↦ hℓ (hInj heq).symm)

/-- A configuration of pairwise distinct tokens on $S_R$ is fixed by one step of hardmax
self-attention with $A = \xi I_d$ ($\xi > 0$). -/
theorem evalHardmax_standardHardmaxSA_noConc {d n : ℕ} {ξ R : ℝ} (γ : ℝ)
    {X₀ : TokenSeq d n} (hξ : 0 < ξ) (hInj : Function.Injective X₀)
    (hSphere : ∀ i : Fin n, X₀ i ∈ hypersphere d R) :
    (standardHardmaxSA γ (ξ • (1 : Matrix (Fin d) (Fin d) ℝ))).evalHardmax X₀ = X₀ := by
  ext i : 1
  have hcl := hardmaxCluster_scalar_eq_singleton_self_of_hypersphere hξ hInj hSphere i
  rw [standardHardmaxSA_evalHardmax_of_singleton γ (ξ • 1) X₀ hcl, ← add_smul, sub_add_cancel,
    one_smul]

/-- Any configuration of pairwise distinct tokens on $S_R$ is an equilibrium for the hardmax
self-attention dynamics with $A = \xi I_d$ ($\xi > 0$). -/
theorem hardmaxDynamics_noConc_eq {d n : ℕ} {ξ R : ℝ} (γ : ℝ) {X₀ : TokenSeq d n}
    (hξ : 0 < ξ) (hInj : Function.Injective X₀)
    (hSphere : ∀ i : Fin n, X₀ i ∈ hypersphere d R) (k : ℕ) :
    hardmaxDynamics (standardHardmaxSA γ (ξ • (1 : Matrix (Fin d) (Fin d) ℝ))) X₀ k = X₀ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [hardmaxDynamics_succ, ih]; exact evalHardmax_standardHardmaxSA_noConc γ hξ hInj hSphere

/-! ### Partial Clustering and Box/Upper-Corner Collapse -/

/-- Partially clustered equilibrium configuration with leader index set `I` and primary leader
`i₁`: tokens in `I` remain fixed and all tokens outside `I` collapse to `X₀ i₁`. -/
def partialClusterEquilibrium {d n : ℕ} (X₀ : TokenSeq d n) (I : Finset (Fin n))
    (i₁ : Fin n) : TokenSeq d n :=
  fun i ↦ if i ∈ I then X₀ i else X₀ i₁

/-- When `i₁ ∈ I`, the token set of `partialClusterEquilibrium X₀ I i₁` equals the image of `I`
under `X₀`. -/
theorem range_partialClusterEquilibrium {d n : ℕ} (X₀ : TokenSeq d n)
    {I : Finset (Fin n)} {i₁ : Fin n} (hi₁ : i₁ ∈ I) :
    Set.range (partialClusterEquilibrium X₀ I i₁) = X₀ '' (I : Set (Fin n)) := by
  ext y
  simp only [Set.mem_range, Set.mem_image, Finset.mem_coe, partialClusterEquilibrium]
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : i ∈ I <;> [exact ⟨i, hi, by simp [hi]⟩; exact ⟨i₁, hi₁, by simp [hi]⟩]
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, by simp [hi]⟩

/-- When `i₁ ∈ I` and `X₀` is injective, `Set.range (partialClusterEquilibrium X₀ I i₁)` has
cardinality `I.card`. -/
theorem ncard_range_partialClusterEquilibrium {d n : ℕ} {X₀ : TokenSeq d n}
    {I : Finset (Fin n)} {i₁ : Fin n} (hi₁ : i₁ ∈ I) (hInj : Function.Injective X₀) :
    (Set.range (partialClusterEquilibrium X₀ I i₁)).ncard = I.card := by
  rw [range_partialClusterEquilibrium X₀ hi₁, Set.ncard_image_of_injective _ hInj,
    Set.ncard_coe_finset]

/-- When `i₁ ∈ I` and `X₀` is injective, the primary leader token `X₀ i₁` appears exactly
`n - I.card + 1` times in `partialClusterEquilibrium X₀ I i₁`. -/
theorem card_filter_eq_leader_partialClusterEquilibrium {d n : ℕ} {X₀ : TokenSeq d n}
    {I : Finset (Fin n)} {i₁ : Fin n} (hi₁ : i₁ ∈ I) (hInj : Function.Injective X₀) :
    (Finset.univ.filter fun i ↦ partialClusterEquilibrium X₀ I i₁ i = X₀ i₁).card =
      n - I.card + 1 := by
  have hfilt : (Finset.univ.filter fun i : Fin n ↦
        partialClusterEquilibrium X₀ I i₁ i = X₀ i₁) = Finset.univ \ (I.erase i₁) := by
    ext i
    simp only [Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_erase,
      partialClusterEquilibrium]
    by_cases hi : i ∈ I
    · by_cases hii₁ : i = i₁ <;> simp [hi, hii₁, hInj.eq_iff]
    · simp [hi]
  rw [hfilt, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
    Finset.card_erase_of_mem hi₁]
  have h1 : 1 ≤ I.card := Finset.card_pos.mpr ⟨i₁, hi₁⟩
  have h2 : I.card ≤ n := by simpa using Finset.card_le_univ I
  omega

/-- Permutation characterization of `partialClusterEquilibrium`: when `i₁ ∈ I`, `X₀` is
injective, and `g : Fin (I.card - 1) ≃ ↑(I.erase i₁)` enumerates the secondary leaders,
`partialClusterEquilibrium X₀ I i₁` equals `X_canon ∘ e` for a permutation `e : Equiv.Perm (Fin n)`
and the canonical grouped sequence `X_canon` placing `X₀ i₁` in the first `n - I.card + 1`
positions followed by `X₀ (g _)`, which has `I.card` distinct tokens. -/
theorem exists_perm_partialClusterEquilibrium {d n : ℕ} {X₀ : TokenSeq d n}
    {I : Finset (Fin n)} {i₁ : Fin n} (hi₁ : i₁ ∈ I) (hInj : Function.Injective X₀)
    (g : Fin (I.card - 1) ≃ ↑(I.erase i₁)) :
    let X_canon : TokenSeq d n := fun k ↦
      if hk : k.val < n - I.card + 1 then X₀ i₁
      else X₀ (g ⟨k.val - (n - I.card + 1), by
        have h1 : 1 ≤ I.card := Finset.card_pos.mpr ⟨i₁, hi₁⟩
        have h2 : I.card ≤ n := by simpa using Finset.card_le_univ I
        omega⟩).1
    ∃ e : Equiv.Perm (Fin n),
      partialClusterEquilibrium X₀ I i₁ = X_canon ∘ e ∧
      (Set.range (X_canon ∘ e)).ncard = I.card := by
  classical
  have h1 : 1 ≤ I.card := Finset.card_pos.mpr ⟨i₁, hi₁⟩
  have h2 : I.card ≤ n := by simpa using Finset.card_le_univ I
  let m : ℕ := n - I.card + 1
  have hcard₀ : Fintype.card {i : Fin n // ¬ (i ∈ I ∧ i ≠ i₁)} = m := by
    rw [Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun i : Fin n ↦ ¬ (i ∈ I ∧ i ≠ i₁)) =
        Finset.univ \ (I.erase i₁) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_erase]
      tauto
    rw [hfilt, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_erase_of_mem hi₁]
    omega
  let e₀ : {i : Fin n // ¬ (i ∈ I ∧ i ≠ i₁)} ≃ {k : Fin n // k.val < m} :=
    (Fintype.equivFinOfCardEq hcard₀).trans
      { toFun := fun j ↦ ⟨⟨j.val, by omega⟩, j.isLt⟩
        invFun := fun k ↦ ⟨k.1.val, k.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  let e₁ : {i : Fin n // i ∈ I ∧ i ≠ i₁} ≃ {k : Fin n // ¬ (k.val < m)} :=
    { toFun := fun i ↦
        ⟨⟨m + (g.symm ⟨i.1, Finset.mem_erase.mpr ⟨i.2.2, i.2.1⟩⟩).val, by omega⟩, by
          dsimp; omega⟩
      invFun := fun k ↦
        ⟨(g ⟨k.1.val - m, by omega⟩).1, by
          have hg := (g ⟨k.1.val - m, by omega⟩).2
          rw [Finset.mem_erase] at hg
          exact ⟨hg.2, hg.1⟩⟩
      left_inv := fun i ↦ by ext; simp
      right_inv := fun k ↦ by
        ext
        have hgs : g.symm ⟨(g ⟨k.1.val - m, by omega⟩).1,
            Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (g ⟨k.1.val - m, by omega⟩).2).1,
              (Finset.mem_erase.mp (g ⟨k.1.val - m, by omega⟩).2).2⟩⟩ =
            ⟨k.1.val - m, by omega⟩ := by
          simp
        simp [hgs]
        omega }
  let e : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (fun i : Fin n ↦ i ∈ I ∧ i ≠ i₁)).symm.trans
      ((Equiv.sumCongr e₁ e₀).trans
        ((Equiv.sumComm _ _).trans (Equiv.sumCompl (fun k : Fin n ↦ k.val < m))))
  have he : partialClusterEquilibrium X₀ I i₁ =
      (fun k : Fin n ↦
        if hk : k.val < m then X₀ i₁
        else X₀ (g ⟨k.val - m, by have hk' := k.isLt; omega⟩).1) ∘ e := by
    ext i : 1
    simp only [Function.comp_apply]
    by_cases hi : i ∈ I ∧ i ≠ i₁
    · have hei : e i = (e₁ ⟨i, hi⟩).1 := by
        simp [e, Equiv.sumCompl_symm_apply_of_pos, hi]
      have hnotlt : ¬ (e i).val < m := by rw [hei]; exact (e₁ ⟨i, hi⟩).2
      simp only [partialClusterEquilibrium, hi.1, ↓reduceIte]
      split_ifs
      have heval : (e i).val - m = (g.symm ⟨i, Finset.mem_erase.mpr ⟨hi.2, hi.1⟩⟩).val := by
        rw [hei]; dsimp [e₁]; omega
      have hidx : (⟨(e i).val - m, by omega⟩ : Fin (I.card - 1)) =
          g.symm ⟨i, Finset.mem_erase.mpr ⟨hi.2, hi.1⟩⟩ := Fin.ext heval
      simp [hidx]
    · have hei : e i = (e₀ ⟨i, hi⟩).1 := by
        simp [e, Equiv.sumCompl_symm_apply_of_neg, hi]
      have hlt : (e i).val < m := by rw [hei]; exact (e₀ ⟨i, hi⟩).2
      split_ifs
      by_cases hiI : i ∈ I
      · have hii₁ : i = i₁ := by_contra fun hne ↦ hi ⟨hiI, hne⟩
        simp [partialClusterEquilibrium, hii₁]
      · simp [partialClusterEquilibrium, hiI]
  refine ⟨e, he, ?_⟩
  rw [← he]
  exact ncard_range_partialClusterEquilibrium hi₁ hInj

private lemma partialClusterEquilibrium_eq_leader {d n : ℕ} {X₀ : TokenSeq d n}
    {I : Finset (Fin n)} {i₁ i : Fin n} (hi : ¬ (i ∈ I ∧ i ≠ i₁)) :
    partialClusterEquilibrium X₀ I i₁ i = X₀ i₁ := by
  by_cases hiI : i ∈ I
  · have hii₁ : i = i₁ := by tauto
    simp [partialClusterEquilibrium, hii₁]
  · simp [partialClusterEquilibrium, hiI]

private lemma hardmaxCluster_scalar_partialConc_aux {d n : ℕ} [NeZero d] {ξ R : ℝ}
    {X : TokenSeq d n} {I : Finset (Fin n)} {i₁ : Fin n} (hξ : 0 < ξ)
    (hInjOn : Set.InjOn X (I : Set (Fin n)))
    (hOut : ∀ i ∉ I, X i ∈ posOrthant d ∧ ∀ c : Fin d, (X i).ofLp c < (X i₁).ofLp c)
    (hLeader : X i₁ ∈ posOrthant d)
    (hNeg : ∀ i ∈ I, i ≠ i₁ → X i ∈ hypersphere d R ∩ negOrthant d) (i : Fin n) :
    hardmaxCluster X (ξ • (1 : Matrix (Fin d) (Fin d) ℝ)) i =
      if i ∈ I ∧ i ≠ i₁ then {i} else {i₁} := by
  split_ifs with hi
  · rcases hi with ⟨hiI, hii₁⟩
    rw [hardmaxCluster_eq_singleton_iff]; intro ℓ hℓ
    obtain ⟨hiSphere, hiNeg⟩ := hNeg i hiI hii₁
    by_cases hℓI : ℓ ∈ I
    · by_cases hℓi₁ : ℓ = i₁
      · subst hℓi₁; exact inner_neg_pos_lt_self hξ hiNeg hLeader
      · have hnorm : ‖X i‖ = ‖X ℓ‖ :=
          (mem_hypersphere_iff.mp hiSphere).trans (mem_hypersphere_iff.mp (hNeg ℓ hℓI hℓi₁).1).symm
        exact inner_lt_self_of_norm_eq hξ hnorm (fun heq ↦ hℓ (hInjOn hiI hℓI heq).symm)
    · exact inner_neg_pos_lt_self hξ hiNeg (hOut ℓ hℓI).1
  · rw [hardmaxCluster_eq_singleton_iff]; intro ℓ hℓ
    have hxi : X i ∈ posOrthant d := by
      by_cases hiI : i ∈ I
      · have hii₁ : i = i₁ := by tauto
        rwa [hii₁]
      · exact (hOut i hiI).1
    refine inner_pos_lt_of_coord_lt hξ hxi fun c ↦ ?_
    by_cases hℓI : ℓ ∈ I
    · exact lt_trans (mem_negOrthant_iff.mp (hNeg ℓ hℓI hℓ).2 c) (mem_posOrthant_iff.mp hLeader c)
    · exact (hOut ℓ hℓI).2 c

/-- General hardmax cluster classification for partial clustering under $A = \xi I_d$ ($\xi > 0$):
secondary leaders $i \in I \setminus \{i_1\}$ select `{i}`, while $i_1$ and non-leaders select
`{i₁}`. -/
theorem hardmaxCluster_scalar_partialConc_eq {d n : ℕ} [NeZero d] {ξ R : ℝ}
    {X₀ : TokenSeq d n} {I : Finset (Fin n)} {i₁ : Fin n} (hξ : 0 < ξ)
    (hInj : Function.Injective X₀)
    (hOut : ∀ i ∉ I, X₀ i ∈ posOrthant d ∧ ∀ c : Fin d, (X₀ i).ofLp c < (X₀ i₁).ofLp c)
    (hLeader : X₀ i₁ ∈ posOrthant d)
    (hNeg : ∀ i ∈ I, i ≠ i₁ → X₀ i ∈ hypersphere d R ∩ negOrthant d) (i : Fin n) :
    hardmaxCluster X₀ (ξ • (1 : Matrix (Fin d) (Fin d) ℝ)) i =
      if i ∈ I ∧ i ≠ i₁ then {i} else {i₁} :=
  hardmaxCluster_scalar_partialConc_aux hξ (fun _ _ _ _ h ↦ hInj h) hOut hLeader hNeg i

/-- One-step collapse at $\gamma = 1$ under the general partial clustering hypotheses. -/
theorem evalHardmax_partialConc_general_of_gamma_eq_one {d n : ℕ} [NeZero d] {ξ R : ℝ}
    {X₀ : TokenSeq d n} {I : Finset (Fin n)} {i₁ : Fin n} (hξ : 0 < ξ)
    (hInj : Function.Injective X₀)
    (hOut : ∀ i ∉ I, X₀ i ∈ posOrthant d ∧ ∀ c : Fin d, (X₀ i).ofLp c < (X₀ i₁).ofLp c)
    (hLeader : X₀ i₁ ∈ posOrthant d)
    (hNeg : ∀ i ∈ I, i ≠ i₁ → X₀ i ∈ hypersphere d R ∩ negOrthant d) :
    (standardHardmaxSA 1 (ξ • (1 : Matrix (Fin d) (Fin d) ℝ))).evalHardmax X₀ =
      partialClusterEquilibrium X₀ I i₁ := by
  ext i : 1
  have hcl := hardmaxCluster_scalar_partialConc_eq hξ hInj hOut hLeader hNeg i
  by_cases hi : i ∈ I ∧ i ≠ i₁
  · have hcl' : hardmaxCluster X₀ (ξ • (1 : Matrix (Fin d) (Fin d) ℝ)) i = {i} := by
      rw [hcl]; split_ifs; rfl
    rw [standardHardmaxSA_evalHardmax_of_singleton 1 (ξ • 1) X₀ hcl']
    simp [partialClusterEquilibrium, hi.1]
  · have hcl' : hardmaxCluster X₀ (ξ • (1 : Matrix (Fin d) (Fin d) ℝ)) i = {i₁} := by
      rw [hcl]; split_ifs; rfl
    rw [standardHardmaxSA_evalHardmax_of_singleton 1 (ξ • 1) X₀ hcl',
      partialClusterEquilibrium_eq_leader hi]; simp

private lemma evalHardmax_partialClusterEquilibrium_fixed {d n : ℕ} [NeZero d] {ξ R : ℝ}
    {X₀ : TokenSeq d n} {I : Finset (Fin n)} {i₁ : Fin n} (hξ : 0 < ξ) (hi₁ : i₁ ∈ I)
    (hInj : Function.Injective X₀) (hLeader : X₀ i₁ ∈ posOrthant d)
    (hNeg : ∀ i ∈ I, i ≠ i₁ → X₀ i ∈ hypersphere d R ∩ negOrthant d) :
    (standardHardmaxSA 1 (ξ • (1 : Matrix (Fin d) (Fin d) ℝ))).evalHardmax
        (partialClusterEquilibrium X₀ I i₁) =
      partialClusterEquilibrium X₀ I i₁ := by
  ext i : 1
  let eq := partialClusterEquilibrium X₀ I i₁
  by_cases hi : i ∈ I ∧ i ≠ i₁
  · obtain ⟨hiSphere, hiNeg⟩ := hNeg i hi.1 hi.2
    have heqi : eq i = X₀ i := by simp [eq, partialClusterEquilibrium, hi.1]
    have hcl : hardmaxCluster eq (ξ • (1 : Matrix (Fin d) (Fin d) ℝ)) i = {i} := by
      rw [hardmaxCluster_eq_singleton_iff]; intro ℓ hℓ; rw [heqi]
      by_cases hℓ' : ℓ ∈ I ∧ ℓ ≠ i₁
      · have heqℓ : eq ℓ = X₀ ℓ := by simp [eq, partialClusterEquilibrium, hℓ'.1]
        have hnorm : ‖X₀ i‖ = ‖X₀ ℓ‖ :=
          (mem_hypersphere_iff.mp hiSphere).trans
            (mem_hypersphere_iff.mp (hNeg ℓ hℓ'.1 hℓ'.2).1).symm
        rw [heqℓ]; exact inner_lt_self_of_norm_eq hξ hnorm (fun heq ↦ hℓ (hInj heq).symm)
      · rw [show eq ℓ = X₀ i₁ from partialClusterEquilibrium_eq_leader hℓ']
        exact inner_neg_pos_lt_self hξ hiNeg hLeader
    rw [standardHardmaxSA_evalHardmax_of_singleton 1 (ξ • 1) eq hcl]; simp; rfl
  · have heqi : eq i = X₀ i₁ := partialClusterEquilibrium_eq_leader hi
    have hcl : ∀ ℓ ∈ hardmaxCluster eq (ξ • (1 : Matrix (Fin d) (Fin d) ℝ)) i, eq ℓ = X₀ i₁ := by
      intro ℓ hℓ
      by_cases hℓ' : ℓ ∈ I ∧ ℓ ≠ i₁
      · exfalso
        have heqℓ : eq ℓ = X₀ ℓ := by simp [eq, partialClusterEquilibrium, hℓ'.1]
        have heqi₁ : eq i₁ = X₀ i₁ := by simp [eq, partialClusterEquilibrium, hi₁]
        have hle := mem_hardmaxCluster_iff.mp hℓ i₁
        rw [heqi, heqℓ, heqi₁] at hle
        exact not_lt_of_ge hle <| inner_pos_lt_of_coord_lt hξ hLeader fun c ↦
          lt_trans (mem_negOrthant_iff.mp (hNeg ℓ hℓ'.1 hℓ'.2).2 c)
            (mem_posOrthant_iff.mp hLeader c)
      · exact partialClusterEquilibrium_eq_leader hℓ'
    rw [standardHardmaxSA_evalHardmax_of_forall_mem 1 (ξ • 1) eq i (X₀ i₁) hcl]
    simpa using heqi.symm

/-- Exact closed-form trajectory under the general partial clustering hypotheses for
$A = \xi I_d$ ($\xi > 0$) and $\gamma \in (0, 1]$. -/
theorem hardmaxDynamics_partialConc_general_eq {d n : ℕ} [NeZero d] {ξ R γ : ℝ}
    {X₀ : TokenSeq d n} {I : Finset (Fin n)} {i₁ : Fin n} (hξ : 0 < ξ)
    (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) (hi₁ : i₁ ∈ I) (hInj : Function.Injective X₀)
    (hOut : ∀ i ∉ I, X₀ i ∈ posOrthant d ∧ ∀ c : Fin d, (X₀ i).ofLp c < (X₀ i₁).ofLp c)
    (hLeader : X₀ i₁ ∈ posOrthant d)
    (hNeg : ∀ i ∈ I, i ≠ i₁ → X₀ i ∈ hypersphere d R ∩ negOrthant d) (k : ℕ) (i : Fin n) :
    hardmaxDynamics (standardHardmaxSA γ (ξ • (1 : Matrix (Fin d) (Fin d) ℝ))) X₀ k i =
      (1 - γ) ^ k • X₀ i + (1 - (1 - γ) ^ k) • partialClusterEquilibrium X₀ I i₁ i := by
  by_cases hγ1 : γ = 1
  · subst hγ1
    induction k generalizing i with
    | zero => simp
    | succ k ih =>
      cases k with
      | zero =>
        rw [hardmaxDynamics_succ, hardmaxDynamics_zero,
          evalHardmax_partialConc_general_of_gamma_eq_one hξ hInj hOut hLeader hNeg]; simp
      | succ k =>
        have hprev : hardmaxDynamics (standardHardmaxSA 1 (ξ • 1)) X₀ (k + 1) =
            partialClusterEquilibrium X₀ I i₁ := by ext j : 1; rw [ih j]; simp
        rw [hardmaxDynamics_succ, hprev,
          evalHardmax_partialClusterEquilibrium_fixed hξ hi₁ hInj hLeader hNeg]; simp
  · have h1γpos : 0 < 1 - γ := sub_pos.mpr (lt_of_le_of_ne hγ.2 hγ1)
    have h1γle : 1 - γ ≤ 1 := sub_le_self 1 hγ.1.le
    induction k generalizing i with
    | zero => simp
    | succ k ih =>
      have hαpos : 0 < (1 - γ) ^ k := pow_pos h1γpos k
      have hαle : (1 - γ) ^ k ≤ 1 := pow_le_one₀ h1γpos.le h1γle
      have hOnI : ∀ j ∈ I, hardmaxDynamics (standardHardmaxSA γ (ξ • 1)) X₀ k j = X₀ j :=
        fun j hj ↦ by rw [ih j]; simp [partialClusterEquilibrium, hj, ← add_smul]
      have hInjOn : Set.InjOn (hardmaxDynamics (standardHardmaxSA γ (ξ • 1)) X₀ k)
          (I : Set (Fin n)) :=
        fun a ha b hb hab ↦ hInj (by rwa [hOnI a ha, hOnI b hb] at hab)
      have hOutk : ∀ j ∉ I,
          hardmaxDynamics (standardHardmaxSA γ (ξ • 1)) X₀ k j ∈ posOrthant d ∧
          ∀ c : Fin d, (hardmaxDynamics (standardHardmaxSA γ (ξ • 1)) X₀ k j).ofLp c <
            (hardmaxDynamics (standardHardmaxSA γ (ξ • 1)) X₀ k i₁).ofLp c := by
        intro j hj; rw [ih j, hOnI i₁ hi₁]
        have heqj : partialClusterEquilibrium X₀ I i₁ j = X₀ i₁ := by
          simp [partialClusterEquilibrium, hj]
        rw [heqj]
        refine ⟨mem_posOrthant_iff.mpr fun c ↦ ?_, fun c ↦ ?_⟩
        · have hjc := mem_posOrthant_iff.mp (hOut j hj).1 c
          have h1c := mem_posOrthant_iff.mp hLeader c
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith
        · have hj1 := (hOut j hj).2 c
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith
      have hLeaderk : hardmaxDynamics (standardHardmaxSA γ (ξ • 1)) X₀ k i₁ ∈ posOrthant d := by
        rwa [hOnI i₁ hi₁]
      have hNegk : ∀ j ∈ I, j ≠ i₁ →
          hardmaxDynamics (standardHardmaxSA γ (ξ • 1)) X₀ k j ∈
            hypersphere d R ∩ negOrthant d :=
        fun j hj hji₁ ↦ by rw [hOnI j hj]; exact hNeg j hj hji₁
      have hcl := hardmaxCluster_scalar_partialConc_aux hξ hInjOn hOutk hLeaderk hNegk i
      rw [hardmaxDynamics_succ]
      by_cases hi : i ∈ I ∧ i ≠ i₁
      · have hcl' : hardmaxCluster (hardmaxDynamics (standardHardmaxSA γ (ξ • 1)) X₀ k)
            (ξ • 1) i = {i} := by rw [hcl]; split_ifs; rfl
        rw [standardHardmaxSA_evalHardmax_of_singleton γ (ξ • 1) _ hcl', hOnI i hi.1]
        simp [partialClusterEquilibrium, hi.1, ← add_smul]
      · have hcl' : hardmaxCluster (hardmaxDynamics (standardHardmaxSA γ (ξ • 1)) X₀ k)
            (ξ • 1) i = {i₁} := by rw [hcl]; split_ifs; rfl
        rw [standardHardmaxSA_evalHardmax_of_singleton γ (ξ • 1) _ hcl', hOnI i₁ hi₁, ih i,
          partialClusterEquilibrium_eq_leader hi]
        exact smul_convex_step γ k (X₀ i) (X₀ i₁)

/-- Asymptotic convergence under the general partial clustering hypotheses for $A = \xi I_d$
($\xi > 0$) and $\gamma \in (0, 1]$. -/
theorem tendsto_hardmaxDynamics_partialConc_general {d n : ℕ} [NeZero d] {ξ R γ : ℝ}
    {X₀ : TokenSeq d n} {I : Finset (Fin n)} {i₁ : Fin n} (hξ : 0 < ξ)
    (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) (hi₁ : i₁ ∈ I) (hInj : Function.Injective X₀)
    (hOut : ∀ i ∉ I, X₀ i ∈ posOrthant d ∧ ∀ c : Fin d, (X₀ i).ofLp c < (X₀ i₁).ofLp c)
    (hLeader : X₀ i₁ ∈ posOrthant d)
    (hNeg : ∀ i ∈ I, i ≠ i₁ → X₀ i ∈ hypersphere d R ∩ negOrthant d) :
    Filter.Tendsto (hardmaxDynamics (standardHardmaxSA γ (ξ • (1 : Matrix (Fin d) (Fin d) ℝ))) X₀)
      Filter.atTop (nhds (partialClusterEquilibrium X₀ I i₁)) :=
  tendsto_convex_traj hγ
    (hardmaxDynamics_partialConc_general_eq hξ hγ hi₁ hInj hOut hLeader hNeg)

private lemma partialConc_openHypercube_hypotheses {d : ℕ} {R : ℝ} {X₀_i X₀_i₁ : Token d}
    (hi : X₀_i ∈ openHypercube d R) (hi₁ : X₀_i₁ = R • onesVec d) :
    X₀_i ∈ posOrthant d ∧ ∀ c : Fin d, X₀_i.ofLp c < X₀_i₁.ofLp c := by
  refine ⟨mem_posOrthant_iff.mpr fun c ↦ ((mem_openHypercube_iff.mp hi) c).1, fun c ↦ ?_⟩
  rw [hi₁, PiLp.smul_apply, ofLp_onesVec, smul_eq_mul, mul_one]
  exact ((mem_openHypercube_iff.mp hi) c).2

/-- Exact closed-form trajectory for partial clustering when non-leaders lie in
`openHypercube d R`, the primary leader is `R • onesVec d`, and secondary leaders lie on
`hypersphere d R ∩ negOrthant d`. -/
theorem hardmaxDynamics_partialConc_eq {d n : ℕ} [NeZero d] {ξ R γ : ℝ}
    {X₀ : TokenSeq d n} {I : Finset (Fin n)} {i₁ : Fin n} (hξ : 0 < ξ) (hR : 0 < R)
    (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) (hi₁ : i₁ ∈ I) (hInj : Function.Injective X₀)
    (hOut : ∀ i ∉ I, X₀ i ∈ openHypercube d R) (hLeader : X₀ i₁ = R • onesVec d)
    (hNeg : ∀ i ∈ I, i ≠ i₁ → X₀ i ∈ hypersphere d R ∩ negOrthant d) (k : ℕ) (i : Fin n) :
    hardmaxDynamics (standardHardmaxSA γ (ξ • (1 : Matrix (Fin d) (Fin d) ℝ))) X₀ k i =
      (1 - γ) ^ k • X₀ i + (1 - (1 - γ) ^ k) • partialClusterEquilibrium X₀ I i₁ i :=
  hardmaxDynamics_partialConc_general_eq hξ hγ hi₁ hInj
    (fun i hi ↦ partialConc_openHypercube_hypotheses (hOut i hi) hLeader)
    (mem_posOrthant_iff.mpr fun c ↦ by simp [hLeader, hR]) hNeg k i

/-- Partial clustering convergence to `partialClusterEquilibrium X₀ I i₁` under $A = \xi I_d$
($\xi > 0$) and $\gamma \in (0, 1]$ when non-leaders lie in `openHypercube d R`, the primary
leader is `R • onesVec d`, and secondary leaders lie on `hypersphere d R ∩ negOrthant d`. -/
theorem tendsto_hardmaxDynamics_partialConc {d n : ℕ} [NeZero d] {ξ R γ : ℝ}
    {X₀ : TokenSeq d n} {I : Finset (Fin n)} {i₁ : Fin n} (hξ : 0 < ξ) (hR : 0 < R)
    (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) (hi₁ : i₁ ∈ I) (hInj : Function.Injective X₀)
    (hOut : ∀ i ∉ I, X₀ i ∈ openHypercube d R) (hLeader : X₀ i₁ = R • onesVec d)
    (hNeg : ∀ i ∈ I, i ≠ i₁ → X₀ i ∈ hypersphere d R ∩ negOrthant d) :
    Filter.Tendsto (hardmaxDynamics (standardHardmaxSA γ (ξ • (1 : Matrix (Fin d) (Fin d) ℝ))) X₀)
      Filter.atTop (nhds (partialClusterEquilibrium X₀ I i₁)) :=
  tendsto_convex_traj hγ (hardmaxDynamics_partialConc_eq hξ hR hγ hi₁ hInj hOut hLeader hNeg)

/-- Every constant sequence $(c, \dots, c)$ is an equilibrium (fixed point) of the discrete-time
hardmax self-attention dynamics `standardHardmaxSA γ A` for all $\gamma \in \mathbb{R}$,
$A \in \mathbb{R}^{d \times d}$, and $k \in \mathbb{N}$. -/
theorem hardmaxDynamics_const_eq {d n : ℕ} (γ : ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (c : Token d) (k : ℕ) :
    hardmaxDynamics (standardHardmaxSA γ A) (fun _ : Fin n ↦ c) k = fun _ ↦ c := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [hardmaxDynamics_succ, ih]
    ext i : 1
    rw [standardHardmaxSA_evalHardmax_of_forall_mem γ A (fun _ ↦ c) i c (fun _ _ ↦ rfl),
      ← add_smul, sub_add_cancel, one_smul]

/-- Under the partial clustering hypotheses, `partialClusterEquilibrium X₀ I i₁` is an equilibrium
(fixed point) of `standardHardmaxSA γ (ξ • 1)` for every $\gamma \in \mathbb{R}$. -/
theorem evalHardmax_partialClusterEquilibrium_eq {d n : ℕ} [NeZero d] {ξ R : ℝ}
    {X₀ : TokenSeq d n} {I : Finset (Fin n)} {i₁ : Fin n} (γ : ℝ) (hξ : 0 < ξ) (hi₁ : i₁ ∈ I)
    (hInj : Function.Injective X₀) (hLeader : X₀ i₁ ∈ posOrthant d)
    (hNeg : ∀ i ∈ I, i ≠ i₁ → X₀ i ∈ hypersphere d R ∩ negOrthant d) :
    (standardHardmaxSA γ (ξ • (1 : Matrix (Fin d) (Fin d) ℝ))).evalHardmax
        (partialClusterEquilibrium X₀ I i₁) =
      partialClusterEquilibrium X₀ I i₁ := by
  have h1 := evalHardmax_partialClusterEquilibrium_fixed hξ hi₁ hInj hLeader hNeg
  ext i : 1
  have hmean : hardmaxMean (partialClusterEquilibrium X₀ I i₁)
      (ξ • (1 : Matrix (Fin d) (Fin d) ℝ)) i = partialClusterEquilibrium X₀ I i₁ i := by
    have hi := congrFun h1 i
    simpa [SALayer.evalHardmax_apply, standardHardmaxSA] using hi
  simp only [SALayer.evalHardmax_apply, standardHardmaxSA, matVec_smul, matVec_one, hmean,
    ← add_smul, sub_add_cancel, one_smul]

/-- Under the partial clustering hypotheses, the discrete-time hardmax dynamics initialized at
`partialClusterEquilibrium X₀ I i₁` remain fixed for all steps $k \in \mathbb{N}$. -/
theorem hardmaxDynamics_partialClusterEquilibrium_eq {d n : ℕ} [NeZero d] {ξ R : ℝ}
    {X₀ : TokenSeq d n} {I : Finset (Fin n)} {i₁ : Fin n} (γ : ℝ) (hξ : 0 < ξ) (hi₁ : i₁ ∈ I)
    (hInj : Function.Injective X₀) (hLeader : X₀ i₁ ∈ posOrthant d)
    (hNeg : ∀ i ∈ I, i ≠ i₁ → X₀ i ∈ hypersphere d R ∩ negOrthant d) (k : ℕ) :
    hardmaxDynamics (standardHardmaxSA γ (ξ • (1 : Matrix (Fin d) (Fin d) ℝ)))
        (partialClusterEquilibrium X₀ I i₁) k =
      partialClusterEquilibrium X₀ I i₁ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [hardmaxDynamics_succ, ih]
    exact evalHardmax_partialClusterEquilibrium_eq γ hξ hi₁ hInj hLeader hNeg

/-- One-step partial clustering convergence at $\gamma = 1$ under the open-hypercube partial
clustering hypotheses. -/
theorem hardmaxDynamics_partialConc_one_of_gamma_eq_one {d n : ℕ} [NeZero d] {ξ R : ℝ}
    {X₀ : TokenSeq d n} {I : Finset (Fin n)} {i₁ : Fin n} (hξ : 0 < ξ) (hR : 0 < R)
    (hInj : Function.Injective X₀)
    (hOut : ∀ i ∉ I, X₀ i ∈ openHypercube d R) (hLeader : X₀ i₁ = R • onesVec d)
    (hNeg : ∀ i ∈ I, i ≠ i₁ → X₀ i ∈ hypersphere d R ∩ negOrthant d) :
    hardmaxDynamics (standardHardmaxSA 1 (ξ • (1 : Matrix (Fin d) (Fin d) ℝ))) X₀ 1 =
      partialClusterEquilibrium X₀ I i₁ :=
  evalHardmax_partialConc_general_of_gamma_eq_one hξ hInj
    (fun i hi ↦ partialConc_openHypercube_hypotheses (hOut i hi) hLeader)
    (mem_posOrthant_iff.mpr fun c ↦ by simp [hLeader, hR]) hNeg

private lemma collapse_box_hypotheses {d : ℕ} {a₁ a₂ : ℝ} {x x₁ : Token d}
    (ha₁ : 0 < a₁) (hx : x ∈ closedHypercube d a₁ a₂) (hx₁ : x₁ ∈ upperCornerSet d a₂) :
    x ∈ posOrthant d ∧ ∀ c : Fin d, x.ofLp c < x₁.ofLp c :=
  ⟨mem_posOrthant_iff.mpr fun c ↦ lt_of_lt_of_le ha₁ ((mem_closedHypercube_iff.mp hx) c).1,
    fun c ↦ lt_of_le_of_lt ((mem_closedHypercube_iff.mp hx) c).2 (mem_upperCornerSet_iff.mp hx₁ c)⟩

/-- Singleton hardmax cluster characterization for the box/upper-corner collapse configuration
with $A = \xi I_d$ ($\xi > 0$). -/
theorem hardmaxCluster_collapse_box_upperCorner {d n : ℕ} [NeZero d] {ξ a₁ a₂ R : ℝ}
    {X₀ : TokenSeq d n} {I : Finset (Fin n)} {i₁ : Fin n} (hξ : 0 < ξ)
    (ha₁ : 0 < a₁) (ha₁₂ : a₁ ≤ a₂) (hInj : Function.Injective X₀)
    (hBox : ∀ i ∉ I, X₀ i ∈ closedHypercube d a₁ a₂)
    (hLeader : X₀ i₁ ∈ upperCornerSet d a₂)
    (hNeg : ∀ i ∈ I, i ≠ i₁ → X₀ i ∈ hypersphere d R ∩ negOrthant d) (i : Fin n) :
    hardmaxCluster X₀ (ξ • (1 : Matrix (Fin d) (Fin d) ℝ)) i =
      if i ∈ I ∧ i ≠ i₁ then {i} else {i₁} :=
  hardmaxCluster_scalar_partialConc_eq hξ hInj
    (fun i hi ↦ collapse_box_hypotheses ha₁ (hBox i hi) hLeader)
    (mem_posOrthant_iff.mpr fun c ↦
      lt_trans (lt_of_lt_of_le ha₁ ha₁₂) (mem_upperCornerSet_iff.mp hLeader c))
    hNeg i

/-- One-step collapse of a sequence whose non-leaders lie in `closedHypercube d a₁ a₂`, whose
primary leader lies in `upperCornerSet d a₂`, and whose remaining leaders lie on
`hypersphere d R ∩ negOrthant d`, for `standardHardmaxSA 1 (ξ • 1)` ($\xi > 0$). -/
theorem evalHardmax_collapse_box_upperCorner_scalar {d n : ℕ} [NeZero d] {ξ a₁ a₂ R : ℝ}
    {X₀ : TokenSeq d n} {I : Finset (Fin n)} {i₁ : Fin n} (hξ : 0 < ξ)
    (ha₁ : 0 < a₁) (ha₁₂ : a₁ ≤ a₂) (hInj : Function.Injective X₀)
    (hBox : ∀ i ∉ I, X₀ i ∈ closedHypercube d a₁ a₂)
    (hLeader : X₀ i₁ ∈ upperCornerSet d a₂)
    (hNeg : ∀ i ∈ I, i ≠ i₁ → X₀ i ∈ hypersphere d R ∩ negOrthant d) :
    (standardHardmaxSA 1 (ξ • (1 : Matrix (Fin d) (Fin d) ℝ))).evalHardmax X₀ =
      partialClusterEquilibrium X₀ I i₁ :=
  evalHardmax_partialConc_general_of_gamma_eq_one hξ hInj
    (fun i hi ↦ collapse_box_hypotheses ha₁ (hBox i hi) hLeader)
    (mem_posOrthant_iff.mpr fun c ↦
      lt_trans (lt_of_lt_of_le ha₁ ha₁₂) (mem_upperCornerSet_iff.mp hLeader c))
    hNeg

/-- One-step hardmax collapse under the self-attention parameters
$(\rho, V, A) = (0, I_d, I_d)$ when non-leaders lie in `closedHypercube d a₁ a₂`
($0 < a_1 \le a_2$), the primary leader lies in `upperCornerSet d a₂`, and secondary leaders lie
in `hypersphere d R ∩ negOrthant d`. -/
theorem evalHardmax_collapse_box_upperCorner {d n : ℕ} [NeZero d] {a₁ a₂ R : ℝ}
    {X₀ : TokenSeq d n} {I : Finset (Fin n)} {i₁ : Fin n}
    (ha₁ : 0 < a₁) (ha₁₂ : a₁ ≤ a₂) (hInj : Function.Injective X₀)
    (hBox : ∀ i ∉ I, X₀ i ∈ closedHypercube d a₁ a₂)
    (hLeader : X₀ i₁ ∈ upperCornerSet d a₂)
    (hNeg : ∀ i ∈ I, i ≠ i₁ → X₀ i ∈ hypersphere d R ∩ negOrthant d) :
    (⟨0, 1, 1⟩ : SALayer d).evalHardmax X₀ = partialClusterEquilibrium X₀ I i₁ := by
  have hSA : (⟨0, 1, 1⟩ : SALayer d) =
      standardHardmaxSA 1 ((1 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    ext <;> simp [standardHardmaxSA]
  rw [hSA]
  exact evalHardmax_collapse_box_upperCorner_scalar zero_lt_one ha₁ ha₁₂ hInj hBox hLeader hNeg

/-! ### Concrete Intended-Domain Non-Vacuity Witnesses in $\mathbb{R}^2$ -/

private noncomputable def tok2 (x y : ℝ) : Token 2 := WithLp.toLp 2 ![x, y]

private lemma tok2_ofLp_zero (x y : ℝ) : (tok2 x y).ofLp 0 = x := rfl

private lemma tok2_ofLp_one (x y : ℝ) : (tok2 x y).ofLp 1 = y := rfl

private lemma tok2_eq_iff {x₁ y₁ x₂ y₂ : ℝ} :
    tok2 x₁ y₁ = tok2 x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  constructor
  · intro h
    exact ⟨by simpa [tok2_ofLp_zero] using congrArg (fun v : Token 2 ↦ v.ofLp 0) h,
      by simpa [tok2_ofLp_one] using congrArg (fun v : Token 2 ↦ v.ofLp 1) h⟩
  · rintro ⟨rfl, rfl⟩; rfl

private lemma inner_tok2 (x₁ y₁ x₂ y₂ : ℝ) :
    ⟪tok2 x₁ y₁, tok2 x₂ y₂⟫ = x₁ * x₂ + y₁ * y₂ := by
  rw [inner_token_eq_sum, Fin.sum_univ_two]
  simp [tok2_ofLp_zero, tok2_ofLp_one]

private lemma norm_tok2_eq {x y R : ℝ} (hR : 0 ≤ R) (hsq : x ^ 2 + y ^ 2 = R ^ 2) :
    ‖tok2 x y‖ = R := by
  rw [← sq_eq_sq₀ (norm_nonneg _) hR, ← real_inner_self_eq_norm_sq, inner_token_eq_sum,
    Fin.sum_univ_two]
  simpa [tok2_ofLp_zero, tok2_ofLp_one, sq] using hsq

/-- Non-vacuity witness in $\mathbb{R}^2$ for the rank-one hardmax self-attention asymptotics
theorem. -/
theorem exists_witness_rank1_asymptotics :
    ∃ (X₀ : TokenSeq 2 3) (v : Token 2) (m M : Fin 3) (γ : ℝ),
      (∀ i : Fin 3, ⟪v, X₀ i⟫ ≠ 0) ∧
      0 < ⟪v, X₀ M⟫ ∧
      ⟪v, X₀ m⟫ < 0 ∧
      (∀ j : Fin 3, j ≠ M → ⟪v, X₀ j⟫ < ⟪v, X₀ M⟫) ∧
      (∀ j : Fin 3, j ≠ m → ⟪v, X₀ m⟫ < ⟪v, X₀ j⟫) ∧
      γ ∈ Set.Ioc (0 : ℝ) 1 ∧
      let eq := rankOneEquilibrium X₀ v m M
      X₀ m ≠ X₀ M ∧
      Filter.Tendsto (hardmaxDynamics (standardHardmaxSA γ (rankOneMat v v)) X₀)
        Filter.atTop (nhds eq) ∧
      (standardHardmaxSA γ (rankOneMat v v)).evalHardmax eq = eq ∧
      0 < (Finset.univ.filter fun i ↦ eq i = X₀ m).card ∧
      0 < (Finset.univ.filter fun i ↦ eq i = X₀ M).card ∧
      (Finset.univ.filter fun i ↦ eq i = X₀ m).card +
        (Finset.univ.filter fun i ↦ eq i = X₀ M).card = 3 := by
  let X₀ : TokenSeq 2 3 := ![tok2 (-2) 0, tok2 (-1) 1, tok2 3 0]
  let v : Token 2 := tok2 1 0
  have h0 : ⟪v, X₀ 0⟫ = -2 := by simp [X₀, v, inner_tok2]
  have h1 : ⟪v, X₀ 1⟫ = -1 := by simp [X₀, v, inner_tok2]
  have h2 : ⟪v, X₀ 2⟫ = 3 := by simp [X₀, v, inner_tok2]
  have hnonzero : ∀ i : Fin 3, ⟪v, X₀ i⟫ ≠ 0 := fun i ↦ by
    fin_cases i <;> norm_num [h0, h1, h2]
  have hMpos : 0 < ⟪v, X₀ 2⟫ := by norm_num [h2]
  have hmneg : ⟪v, X₀ 0⟫ < 0 := by norm_num [h0]
  have hM : ∀ j : Fin 3, j ≠ 2 → ⟪v, X₀ j⟫ < ⟪v, X₀ 2⟫ := fun j hj ↦ by
    fin_cases j <;> simp at hj <;> norm_num [h0, h1, h2]
  have hm : ∀ j : Fin 3, j ≠ 0 → ⟪v, X₀ 0⟫ < ⟪v, X₀ j⟫ := fun j hj ↦ by
    fin_cases j <;> simp at hj <;> norm_num [h0, h1, h2]
  have hγ : (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hmain := lemma_rank1_asymptotics hnonzero hMpos hmneg hM hm hγ
  exact ⟨X₀, v, 0, 2, 1 / 2, hnonzero, hMpos, hmneg, hM, hm, hγ,
    hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2.1, hmain.2.2.2.2.1, hmain.2.2.2.2.2.1⟩

/-- Non-vacuity witness in $\mathbb{R}^2$ for scalar-identity full clustering. -/
theorem exists_witness_fullConc :
    ∃ (X₀ : TokenSeq 2 3) (iStar : Fin 3) (ξ R γ : ℝ),
      0 < ξ ∧ 0 < R ∧ γ ∈ Set.Ioc (0 : ℝ) 1 ∧
      Function.Injective X₀ ∧
      (∀ i : Fin 3, i ≠ iStar → X₀ i ∈ openHypercube 2 R) ∧
      X₀ iStar = R • onesVec 2 ∧
      Filter.Tendsto
        (hardmaxDynamics (standardHardmaxSA γ (ξ • (1 : Matrix (Fin 2) (Fin 2) ℝ))) X₀)
        Filter.atTop (nhds (fun _ : Fin 3 ↦ X₀ iStar)) := by
  let X₀ : TokenSeq 2 3 := ![tok2 1 (1 / 2), tok2 (3 / 2) 1, tok2 2 2]
  have hγ : (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hInj : Function.Injective X₀ := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp [X₀, tok2_eq_iff] at h ⊢
  have hBox : ∀ i : Fin 3, i ≠ 2 → X₀ i ∈ openHypercube 2 2 := fun i hi ↦ by
    rw [mem_openHypercube_iff]; intro c
    fin_cases i <;> fin_cases c <;>
      simp [X₀, tok2_ofLp_zero, tok2_ofLp_one] at hi ⊢ <;> norm_num
  have hLeader : X₀ 2 = (2 : ℝ) • onesVec 2 := by
    ext c; fin_cases c <;> simp [X₀, tok2_ofLp_zero, tok2_ofLp_one]
  exact ⟨X₀, 2, 1, 2, 1 / 2, zero_lt_one, by norm_num, hγ, hInj, hBox, hLeader,
    tendsto_hardmaxDynamics_fullConc zero_lt_one (by norm_num) hγ hBox hLeader⟩

/-- Non-vacuity witness in $\mathbb{R}^2$ for scalar-identity hypersphere no-clustering. -/
theorem exists_witness_noConc :
    ∃ (X₀ : TokenSeq 2 3) (ξ R γ : ℝ),
      0 < ξ ∧ 0 < R ∧ γ ∈ Set.Ioc (0 : ℝ) 1 ∧
      Function.Injective X₀ ∧
      (∀ i : Fin 3, X₀ i ∈ hypersphere 2 R) ∧
      ∀ k : ℕ,
        hardmaxDynamics (standardHardmaxSA γ (ξ • (1 : Matrix (Fin 2) (Fin 2) ℝ))) X₀ k = X₀ := by
  let X₀ : TokenSeq 2 3 := ![tok2 5 0, tok2 0 5, tok2 (-3) (-4)]
  have hγ : (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hInj : Function.Injective X₀ := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp [X₀, tok2_eq_iff] at h ⊢
  have hSphere : ∀ i : Fin 3, X₀ i ∈ hypersphere 2 5 := fun i ↦ by
    rw [mem_hypersphere_iff]
    fin_cases i <;> exact norm_tok2_eq (by norm_num) (by norm_num)
  exact ⟨X₀, 1, 5, 1 / 2, zero_lt_one, by norm_num, hγ, hInj, hSphere,
    hardmaxDynamics_noConc_eq (1 / 2) zero_lt_one hInj hSphere⟩

/-- Non-vacuity witness in $\mathbb{R}^2$ for scalar-identity partial clustering with two
clusters. -/
theorem exists_witness_partialConc :
    ∃ (X₀ : TokenSeq 2 4) (I : Finset (Fin 4)) (i₁ : Fin 4) (ξ R γ : ℝ),
      0 < ξ ∧ 0 < R ∧ γ ∈ Set.Ioc (0 : ℝ) 1 ∧
      i₁ ∈ I ∧ I.card = 2 ∧
      Function.Injective X₀ ∧
      (∀ i ∉ I, X₀ i ∈ openHypercube 2 R) ∧
      X₀ i₁ = R • onesVec 2 ∧
      (∀ i ∈ I, i ≠ i₁ → X₀ i ∈ hypersphere 2 R ∩ negOrthant 2) ∧
      Filter.Tendsto
        (hardmaxDynamics (standardHardmaxSA γ (ξ • (1 : Matrix (Fin 2) (Fin 2) ℝ))) X₀)
        Filter.atTop (nhds (partialClusterEquilibrium X₀ I i₁)) ∧
      (Set.range (partialClusterEquilibrium X₀ I i₁)).ncard = 2 ∧
      (Finset.univ.filter fun i ↦ partialClusterEquilibrium X₀ I i₁ i = X₀ i₁).card = 3 := by
  let X₀ : TokenSeq 2 4 := ![tok2 5 5, tok2 (-3) (-4), tok2 1 2, tok2 3 1]
  let I : Finset (Fin 4) := {0, 1}
  have hγ : (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hi₁ : (0 : Fin 4) ∈ I := by decide
  have hIcard : I.card = 2 := by decide
  have hInj : Function.Injective X₀ := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp [X₀, tok2_eq_iff] at h ⊢ <;> norm_num at h
  have hOut : ∀ i ∉ I, X₀ i ∈ openHypercube 2 5 := fun i hi ↦ by
    rw [mem_openHypercube_iff]; intro c
    fin_cases i <;> fin_cases c <;>
      simp [I, X₀, tok2_ofLp_zero, tok2_ofLp_one] at hi ⊢ <;> norm_num
  have hLeader : X₀ 0 = (5 : ℝ) • onesVec 2 := by
    ext c; fin_cases c <;> simp [X₀, tok2_ofLp_zero, tok2_ofLp_one]
  have hNeg : ∀ i ∈ I, i ≠ 0 → X₀ i ∈ hypersphere 2 5 ∩ negOrthant 2 := fun i hi hne ↦ by
    fin_cases i
    · exact False.elim (hne rfl)
    · refine ⟨mem_hypersphere_iff.mpr (norm_tok2_eq (by norm_num) (by norm_num)),
        mem_negOrthant_iff.mpr fun c ↦ ?_⟩
      fin_cases c <;> simp [X₀, tok2_ofLp_zero, tok2_ofLp_one]
    · simp [I] at hi
    · simp [I] at hi
  refine ⟨X₀, I, 0, 1, 5, 1 / 2, zero_lt_one, by norm_num, hγ, hi₁, hIcard, hInj, hOut, hLeader,
    hNeg, tendsto_hardmaxDynamics_partialConc zero_lt_one (by norm_num) hγ hi₁ hInj hOut hLeader
      hNeg, ?_, ?_⟩
  · rw [ncard_range_partialClusterEquilibrium hi₁ hInj, hIcard]
  · rw [card_filter_eq_leader_partialClusterEquilibrium hi₁ hInj, hIcard]

end Papers.arxiv_2502_02270

end
