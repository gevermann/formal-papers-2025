module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noémie C. Combe, "Quantum Geometry insights
   in Deep Learning", arXiv:2503.02655 (v1), https://arxiv.org/abs/2503.02655. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02655.BoltzmannEnergy

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Renormalization Group Coarse-Graining, 2D Ising Model, and RBM Free Energy

Formalizes Section 4 and Subsection 4.1 of Combe, *Quantum Geometry insights in Deep Learning*
(`arXiv:2503.02655v1`), under standard Lean axioms:

* **Coarse-graining and RG flow**: Pushforward measure $\nu = \pi_\# \mu$ satisfying
  $\nu(B) = \mu(\pi^{-1}(B))$ and semigroup composition
  $(\pi_2 \circ \pi_1)_\# \mu = \pi_{2\#}(\pi_{1\#} \mu)$.
* **Boltzmann entropy**: $\mathscr{S} = k_B \ln m$, its additivity on independent subsystems, and
  monotonicity in microstate multiplicity.
* **Wilson's RG effective Hamiltonian**:
  $H_{\mathrm{eff}}(y) = -\ln \sum_{x : \pi(x) = y} e^{-H(x)}$, satisfying
  $e^{-H_{\mathrm{eff}}(y)} = \sum_{x : \pi(x) = y} e^{-H(x)}$, partition function invariance
  $Z_{\mathrm{eff}} = Z$, and coarse-grained Boltzmann probability consistency.
* **2D Ising model on an $L \times L$ lattice**: Nearest-neighbor spin Hamiltonian
  $H(s) = -J \sum_{\langle u, v \rangle} s_u s_v$, partition function $Z$, Gibbs distribution
  $P(s) = Z^{-1} e^{-\beta H(s)}$, global $\mathbb{Z}_2$ spin-flip invariance, and $2 \times 2$
  block-spin coarse-graining on a $4 \times 4$ lattice.
* **Restricted Boltzmann Machine (RBM) exact free energy**: Algebraic factorization proving
  $\exp(-F(v)) = \sum_h \exp(-E(v, h))$ for
  $F(v) = -\sum_i a_i v_i - \sum_j \log(1 + \exp(b_j + \sum_i W_{ij} v_i))$, identifying $F(v)$
  as the exact Wilson RG effective Hamiltonian over visible configurations.

## Main declarations

* `Papers.arxiv_2503_02655.coarseGrainedMeasure`: Coarse-grained pushforward measure
  $\nu = \pi_\# \mu$.
* `Papers.arxiv_2503_02655.coarseGrainedMeasure_comp`: Semigroup composition of RG maps.
* `Papers.arxiv_2503_02655.boltzmannEntropy`: Boltzmann entropy $\mathscr{S} = k_B \log m$.
* `Papers.arxiv_2503_02655.wilsonEffectiveHamiltonian`: Wilson's RG effective Hamiltonian
  $H_{\mathrm{eff}}$.
* `Papers.arxiv_2503_02655.partitionFunction_wilsonEffectiveHamiltonian`: Partition function
  invariance $Z_{\mathrm{eff}} = Z$.
* `Papers.arxiv_2503_02655.isingHamiltonian2D`: 2D Ising Hamiltonian
  $H(s) = -J \sum_{\langle u, v \rangle} s_u s_v$.
* `Papers.arxiv_2503_02655.isingHamiltonian2D_neg`: Global $\mathbb{Z}_2$ spin-flip invariance.
* `Papers.arxiv_2503_02655.rbmJointEnergy`: RBM joint energy $E(v, h)$.
* `Papers.arxiv_2503_02655.rbmFreeEnergy`: Explicit RBM free energy $F(v)$.
* `Papers.arxiv_2503_02655.exp_neg_rbmFreeEnergy_eq_sum_hidden`: Exact RBM marginalization
  identity $\exp(-F(v)) = \sum_h \exp(-E(v, h))$.

## Source correspondence

* `main.tex`, Section 4 (`An Alternative Approach via
  Renormalization Group (RG) Flow`, lines 457–521) and Subsection 4.1 (`Example`, lines 522–618,
  Eqs. (11)–(19)).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace Papers.arxiv_2503_02655

/-! ### 1. Coarse-Graining Pushforward, Boltzmann Entropy, and Wilson RG -/

section CoarseGrainingAndWilsonRG

/-- Coarse-grained probability measure $\nu = \pi_\# \mu$ induced by a measurable coarse-graining
map $\pi : X \to Y$. -/
noncomputable def coarseGrainedMeasure {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (proj : X → Y) (μ : Measure X) : Measure Y :=
  μ.map proj

lemma coarseGrainedMeasure_apply {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {proj : X → Y} (hproj : Measurable proj) (μ : Measure X) {B : Set Y} (hB : MeasurableSet B) :
    coarseGrainedMeasure proj μ B = μ (proj ⁻¹' B) :=
  Measure.map_apply hproj hB

/-- Semigroup composition of renormalization group coarse-graining transformations:
$(\pi_2 \circ \pi_1)_\# \mu = \pi_{2\#}(\pi_{1\#} \mu)$. -/
theorem coarseGrainedMeasure_comp {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] {proj₁ : X → Y} {proj₂ : Y → Z} (hproj₁ : Measurable proj₁)
    (hproj₂ : Measurable proj₂) (μ : Measure X) :
    coarseGrainedMeasure (proj₂ ∘ proj₁) μ =
      coarseGrainedMeasure proj₂ (coarseGrainedMeasure proj₁ μ) :=
  (Measure.map_map hproj₂ hproj₁).symm

/-- Boltzmann entropy $\mathscr{S} = k_B \ln m$ of a macrostate with microstate multiplicity `m`. -/
@[expose] noncomputable def boltzmannEntropy (kB m : ℝ) : ℝ :=
  kB * Real.log m

lemma boltzmannEntropy_def (kB m : ℝ) : boltzmannEntropy kB m = kB * Real.log m := rfl

/-- Additivity of Boltzmann entropy under multiplicative microstate counts $m = m_1 m_2$. -/
theorem boltzmannEntropy_mul (kB : ℝ) {m₁ m₂ : ℝ} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) :
    boltzmannEntropy kB (m₁ * m₂) = boltzmannEntropy kB m₁ + boltzmannEntropy kB m₂ := by
  simp only [boltzmannEntropy_def, Real.log_mul hm₁ hm₂, mul_add]

/-- Monotonicity of Boltzmann entropy in the microstate multiplicity for $k_B \ge 0$. -/
theorem boltzmannEntropy_mono {kB m₁ m₂ : ℝ} (hk : 0 ≤ kB) (hm₁ : 0 < m₁) (hm : m₁ ≤ m₂) :
    boltzmannEntropy kB m₁ ≤ boltzmannEntropy kB m₂ :=
  mul_le_mul_of_nonneg_left (Real.log_le_log hm₁ hm) hk

/-- Wilson's renormalization group effective Hamiltonian
$H_{\mathrm{eff}}(y) = -\ln \sum_{x \in X : \pi(x) = y} e^{-H(x)}$ on macrostates `y : Y`. -/
@[expose] noncomputable def wilsonEffectiveHamiltonian {X Y : Type*} [Fintype X] [DecidableEq Y]
    (proj : X → Y) (H : X → ℝ) (y : Y) : ℝ :=
  -Real.log (∑ x ∈ Finset.univ.filter (fun x ↦ proj x = y), Real.exp (-H x))

lemma wilsonEffectiveHamiltonian_def {X Y : Type*} [Fintype X] [DecidableEq Y]
    (proj : X → Y) (H : X → ℝ) (y : Y) :
    wilsonEffectiveHamiltonian proj H y =
      -Real.log (∑ x ∈ Finset.univ.filter (fun x ↦ proj x = y), Real.exp (-H x)) := rfl

/-- **Wilson's RG fiber identity**: for every macrostate $y$ in the image of $\pi$,
$\exp(-H_{\mathrm{eff}}(y)) = \sum_{x : \pi(x) = y} \exp(-H(x))$. -/
theorem exp_neg_wilsonEffectiveHamiltonian_eq_sum {X Y : Type*} [Fintype X] [DecidableEq Y]
    {proj : X → Y} (hproj : Function.Surjective proj) (H : X → ℝ) (y : Y) :
    Real.exp (-wilsonEffectiveHamiltonian proj H y) =
      ∑ x ∈ Finset.univ.filter (fun x ↦ proj x = y), Real.exp (-H x) := by
  rw [wilsonEffectiveHamiltonian_def, neg_neg]
  obtain ⟨x₀, rfl⟩ := hproj y
  refine Real.exp_log (Finset.sum_pos (fun x _ ↦ Real.exp_pos (-H x)) ?_)
  exact ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, rfl⟩⟩

/-- **Partition function invariance under Wilson RG**:
$Z(H_{\mathrm{eff}}) = \sum_{y \in Y} e^{-H_{\mathrm{eff}}(y)} = \sum_{x \in X} e^{-H(x)} = Z(H)$.
-/
theorem partitionFunction_wilsonEffectiveHamiltonian {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq Y] {proj : X → Y} (hproj : Function.Surjective proj) (H : X → ℝ) :
    partitionFunction (wilsonEffectiveHamiltonian proj H) = partitionFunction H := by
  simp only [partitionFunction_def, exp_neg_wilsonEffectiveHamiltonian_eq_sum hproj]
  exact Finset.sum_fiberwise Finset.univ proj (fun x ↦ Real.exp (-H x))

/-- Macrostate Boltzmann probabilities under $H_{\mathrm{eff}}$ equal the pushforward fiber sums
of microscopic Boltzmann probabilities under $H$. -/
theorem boltzmannProb_wilsonEffectiveHamiltonian {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq Y] {proj : X → Y} (hproj : Function.Surjective proj) (H : X → ℝ) (y : Y) :
    boltzmannProb (wilsonEffectiveHamiltonian proj H) y =
      ∑ x ∈ Finset.univ.filter (fun x ↦ proj x = y), boltzmannProb H x := by
  simp only [boltzmannProb_def, exp_neg_wilsonEffectiveHamiltonian_eq_sum hproj,
    partitionFunction_wilsonEffectiveHamiltonian hproj, Finset.sum_div]

end CoarseGrainingAndWilsonRG

/-! ### 2. 2D Ising Model on an $L \times L$ Lattice -/

section IsingModel2D

/-- Spin value $s \in \{-1, +1\}$ encoded by `Bool` (`true ↦ +1`, `false ↦ -1`). -/
@[expose] def spinSign (b : Bool) : ℝ :=
  if b then 1 else -1

@[simp]
lemma spinSign_true : spinSign true = 1 := rfl

@[simp]
lemma spinSign_false : spinSign false = -1 := rfl

@[simp]
lemma spinSign_not (b : Bool) : spinSign (!b) = -spinSign b := by
  cases b <;> simp [spinSign]

lemma spinSign_sq (b : Bool) : spinSign b ^ 2 = 1 := by
  cases b <;> simp [spinSign]

/-- Directed nearest-neighbor bond predicate on an $L \times L$ lattice `Fin L × Fin L`
(rightward horizontal neighbor or upward vertical neighbor, counting each undirected
nearest-neighbor edge $\langle u, v \rangle$ once). -/
def isingDirectedBond {L : ℕ} (u v : Fin L × Fin L) : Prop :=
  (u.1.1 + 1 = v.1.1 ∧ u.2 = v.2) ∨ (u.1 = v.1 ∧ u.2.1 + 1 = v.2.1)

instance decidableIsingDirectedBond {L : ℕ} (u v : Fin L × Fin L) :
    Decidable (isingDirectedBond u v) :=
  inferInstanceAs (Decidable ((u.1.1 + 1 = v.1.1 ∧ u.2 = v.2) ∨ (u.1 = v.1 ∧ u.2.1 + 1 = v.2.1)))

/-- 2D Ising Hamiltonian $H(s) = -J \sum_{\langle u, v \rangle} s_u s_v$ on an $L \times L$
lattice. -/
noncomputable def isingHamiltonian2D {L : ℕ} (J : ℝ) (s : Fin L × Fin L → Bool) : ℝ :=
  -J * ∑ p ∈ Finset.univ.filter (fun p : (Fin L × Fin L) × (Fin L × Fin L) ↦
    isingDirectedBond p.1 p.2), spinSign (s p.1) * spinSign (s p.2)

/-- **Global $\mathbb{Z}_2$ spin-flip symmetry** of the 2D Ising Hamiltonian: $H(-s) = H(s)$. -/
theorem isingHamiltonian2D_not {L : ℕ} (J : ℝ) (s : Fin L × Fin L → Bool) :
    isingHamiltonian2D J (fun u ↦ !s u) = isingHamiltonian2D J s := by
  simp only [isingHamiltonian2D, spinSign_not, neg_mul_neg]

/-- 2D Ising partition function $Z(\beta) = \sum_s \exp(-\beta H(s))$ at inverse temperature
$\beta$. -/
noncomputable def isingPartitionFunction2D {L : ℕ} (J β : ℝ) : ℝ :=
  partitionFunction (fun s : Fin L × Fin L → Bool ↦ β * isingHamiltonian2D J s)

/-- 2D Ising Gibbs-Boltzmann probability $P(s) = Z(\beta)^{-1} \exp(-\beta H(s))$. -/
noncomputable def isingBoltzmannProb2D {L : ℕ} (J β : ℝ) (s : Fin L × Fin L → Bool) : ℝ :=
  boltzmannProb (fun s' : Fin L × Fin L → Bool ↦ β * isingHamiltonian2D J s') s

/-- Global $\mathbb{Z}_2$ invariance of the 2D Ising Gibbs distribution: $P(-s) = P(s)$. -/
theorem isingBoltzmannProb2D_not {L : ℕ} (J β : ℝ) (s : Fin L × Fin L → Bool) :
    isingBoltzmannProb2D J β (fun u ↦ !s u) = isingBoltzmannProb2D J β s := by
  simp only [isingBoltzmannProb2D, boltzmannProb_def, isingHamiltonian2D_not]

/-- $2 \times 2$ block-spin coarse-graining map from a $4 \times 4$ lattice configuration
`s : Fin 4 × Fin 4 → Bool` to a $2 \times 2$ macro-configuration `Fin 2 × Fin 2 → Bool` via
block majority rule (sum of four spins in the $2 \times 2$ block $> 0$). -/
def blockSpinCoarseGrain4x4 (s : Fin 4 × Fin 4 → Bool) (b : Fin 2 × Fin 2) : Bool :=
  let i0 : Fin 4 := ⟨2 * b.1.1, by omega⟩
  let i1 : Fin 4 := ⟨2 * b.1.1 + 1, by omega⟩
  let j0 : Fin 4 := ⟨2 * b.2.1, by omega⟩
  let j1 : Fin 4 := ⟨2 * b.2.1 + 1, by omega⟩
  let cnt : ℕ :=
    (if s (i0, j0) then 1 else 0) + (if s (i0, j1) then 1 else 0) +
    (if s (i1, j0) then 1 else 0) + (if s (i1, j1) then 1 else 0)
  decide (2 ≤ cnt)

/-- The $2 \times 2$ block-spin coarse-graining map on a $4 \times 4$ lattice is surjective onto
all $2 \times 2$ macro-configurations. -/
theorem surjective_blockSpinCoarseGrain4x4 :
    Function.Surjective blockSpinCoarseGrain4x4 := by
  intro y
  refine ⟨fun u ↦ y (⟨u.1.1 / 2, by omega⟩, ⟨u.2.1 / 2, by omega⟩), ?_⟩
  ext b
  have hi0 : (2 * b.1.1) / 2 = b.1.1 := by omega
  have hi1 : (2 * b.1.1 + 1) / 2 = b.1.1 := by omega
  have hj0 : (2 * b.2.1) / 2 = b.2.1 := by omega
  have hj1 : (2 * b.2.1 + 1) / 2 = b.2.1 := by omega
  have hf0 : (⟨(2 * b.1.1) / 2, by omega⟩ : Fin 2) = b.1 := Fin.ext hi0
  have hf1 : (⟨(2 * b.1.1 + 1) / 2, by omega⟩ : Fin 2) = b.1 := Fin.ext hi1
  have hg0 : (⟨(2 * b.2.1) / 2, by omega⟩ : Fin 2) = b.2 := Fin.ext hj0
  have hg1 : (⟨(2 * b.2.1 + 1) / 2, by omega⟩ : Fin 2) = b.2 := Fin.ext hj1
  simp only [blockSpinCoarseGrain4x4, hf0, hf1, hg0, hg1]
  cases y b <;> decide

end IsingModel2D

/-! ### 3. Restricted Boltzmann Machine (RBM) Joint Energy and Exact Free Energy -/

section RBMFreeEnergy

/-- Binary hidden unit value $h_j \in \{0, 1\}$ encoded by `Bool`. -/
@[expose] def hiddenBit (b : Bool) : ℝ :=
  if b then 1 else 0

@[simp]
lemma hiddenBit_true : hiddenBit true = 1 := rfl

@[simp]
lemma hiddenBit_false : hiddenBit false = 0 := rfl

/-- Joint energy function of a Restricted Boltzmann Machine (RBM):
$$E(v, h) = -\sum_{i=1}^{n_v} a_i v_i - \sum_{j=1}^{n_h} b_j h_j - \sum_{i, j} v_i W_{ij} h_j.$$ -/
noncomputable def rbmJointEnergy {nv nh : ℕ} (a : Fin nv → ℝ) (b : Fin nh → ℝ)
    (W : Matrix (Fin nv) (Fin nh) ℝ) (v : Fin nv → ℝ) (h : Fin nh → Bool) : ℝ :=
  -(∑ i : Fin nv, a i * v i) - (∑ j : Fin nh, b j * hiddenBit (h j)) -
    ∑ i : Fin nv, ∑ j : Fin nh, v i * W i j * hiddenBit (h j)

/-- Explicit free energy of a visible configuration $v$ in an RBM:
$$F(v) = -\sum_{i=1}^{n_v} a_i v_i -
  \sum_{j=1}^{n_h} \log\left(1 + \exp\left(b_j + \sum_{i=1}^{n_v} W_{ij} v_i\right)\right).$$ -/
noncomputable def rbmFreeEnergy {nv nh : ℕ} (a : Fin nv → ℝ) (b : Fin nh → ℝ)
    (W : Matrix (Fin nv) (Fin nh) ℝ) (v : Fin nv → ℝ) : ℝ :=
  -(∑ i : Fin nv, a i * v i) -
    ∑ j : Fin nh, Real.log (1 + Real.exp (b j + ∑ i : Fin nv, W i j * v i))

/-- **Exact RBM Free Energy Identity**: integrating out the binary hidden layer
$h \in \{0, 1\}^{n_h}$ yields $\exp(-F(v)) = \sum_{h \in \{0, 1\}^{n_h}} \exp(-E(v, h))$
identically for every visible configuration $v$. -/
theorem exp_neg_rbmFreeEnergy_eq_sum_hidden {nv nh : ℕ} (a : Fin nv → ℝ) (b : Fin nh → ℝ)
    (W : Matrix (Fin nv) (Fin nh) ℝ) (v : Fin nv → ℝ) :
    Real.exp (-rbmFreeEnergy a b W v) =
      ∑ h : Fin nh → Bool, Real.exp (-rbmJointEnergy a b W v h) := by
  let θ : Fin nh → ℝ := fun j ↦ b j + ∑ i : Fin nv, W i j * v i
  have h_lhs :
      Real.exp (-rbmFreeEnergy a b W v) =
        Real.exp (∑ i : Fin nv, a i * v i) * ∏ j : Fin nh, (1 + Real.exp (θ j)) := by
    have hneg :
        -rbmFreeEnergy a b W v =
          (∑ i : Fin nv, a i * v i) + ∑ j : Fin nh, Real.log (1 + Real.exp (θ j)) := by
      simp only [rbmFreeEnergy, θ]
      ring
    rw [hneg, Real.exp_add,
      Real.exp_sum (s := Finset.univ) (f := fun j : Fin nh ↦ Real.log (1 + Real.exp (θ j)))]
    refine congrArg (Real.exp (∑ i : Fin nv, a i * v i) * ·) ?_
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    refine Real.exp_log ?_
    linarith [Real.exp_pos (θ j)]
  have h_energy : ∀ h : Fin nh → Bool,
      -rbmJointEnergy a b W v h =
        (∑ i : Fin nv, a i * v i) + ∑ j : Fin nh, θ j * hiddenBit (h j) := by
    intro h
    simp only [rbmJointEnergy, θ]
    have hcomm :
        (∑ i : Fin nv, ∑ j : Fin nh, v i * W i j * hiddenBit (h j)) =
          ∑ j : Fin nh, ∑ i : Fin nv, v i * W i j * hiddenBit (h j) :=
      Finset.sum_comm (β := ℝ)
    rw [hcomm]
    have hsum_j :
        (∑ j : Fin nh, (b j + ∑ i : Fin nv, W i j * v i) * hiddenBit (h j)) =
          (∑ j : Fin nh, b j * hiddenBit (h j)) +
            ∑ j : Fin nh, ∑ i : Fin nv, v i * W i j * hiddenBit (h j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [add_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  have h_rhs :
      (∑ h : Fin nh → Bool, Real.exp (-rbmJointEnergy a b W v h)) =
        Real.exp (∑ i : Fin nv, a i * v i) * ∏ j : Fin nh, (1 + Real.exp (θ j)) := by
    simp_rw [h_energy, Real.exp_add, ← Finset.mul_sum, Real.exp_sum]
    congr 1
    rw [← Fintype.prod_sum (f := fun j (x : Bool) ↦ Real.exp (θ j * hiddenBit x))]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [add_comm]
  rw [h_lhs, h_rhs]

/-- **RBM marginal distribution as a Boltzmann distribution**: for any finite visible state space
`V` embedded via `vis : V → (Fin nv → ℝ)`, the RBM marginal probability
$P(v) = Z^{-1} \sum_h \exp(-E(\mathrm{vis}(v), h))$ equals the Boltzmann distribution
of the free energy $F(\mathrm{vis}(v))$. -/
theorem rbmMarginalProb_eq_boltzmann_freeEnergy {V : Type*} [Fintype V] {nv nh : ℕ}
    (a : Fin nv → ℝ) (b : Fin nh → ℝ) (W : Matrix (Fin nv) (Fin nh) ℝ)
    (vis : V → (Fin nv → ℝ)) (v : V) :
    marginalBoltzmannProb (fun p : V × (Fin nh → Bool) ↦ rbmJointEnergy a b W (vis p.1) p.2) v =
      boltzmannProb (fun v' : V ↦ rbmFreeEnergy a b W (vis v')) v := by
  have hpart :
      partitionFunction (fun p : V × (Fin nh → Bool) ↦ rbmJointEnergy a b W (vis p.1) p.2) =
        partitionFunction (fun v' : V ↦ rbmFreeEnergy a b W (vis v')) := by
    simp only [partitionFunction_def, exp_neg_rbmFreeEnergy_eq_sum_hidden]
    exact Fintype.sum_prod_type' (fun v' h ↦ Real.exp (-rbmJointEnergy a b W (vis v') h))
  rw [marginalBoltzmannProb_def, boltzmannProb_def]
  dsimp only
  rw [← exp_neg_rbmFreeEnergy_eq_sum_hidden, hpart]

end RBMFreeEnergy

end Papers.arxiv_2503_02655
