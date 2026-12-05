module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Drapeau, Shreya Banerjee, Stefanos
   Kourtis, "Counting with the quantum alternating operator ansatz", arXiv:2503.07720,
   https://arxiv.org/abs/2503.07720, DOI: https://doi.org/10.1088/2058-9565/ae57d6. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF.ExactOne
public import CslibFrontier.Logics.Propositional.CNF.NotAllEqual
public import Papers.arxiv_2503_07720.QAOA

/-!
# Ising Formulations of Positive `#NAE3SAT` and Positive `#1-in-3SAT`

Formalization of the Ising Hamiltonian mappings in Section 5
(`sec:solving-sharp-P-complete-problems-with-vqcount`, Eq. (11), `eq:Ising`, `main.tex` L239–255)
of *Counting with the quantum alternating operator ansatz* (`arXiv:2503.07720`).

## Main definitions

* `Papers.arxiv_2503_07720.Pos3Clause`: a positive 3-literal clause on `Fin n`.
* `Papers.arxiv_2503_07720.pos3ToCNF`: conversion to `Cslib.Logic.PL.CNF (Fin n)`.
* `Papers.arxiv_2503_07720.spin`: Boolean-to-spin transformation `σ_i = 2 x_i - 1 ∈ {-1, +1}`.
* `Papers.arxiv_2503_07720.isingHamiltonian`: Ising Hamiltonian
  `H_P = -∑_{(i,j) ∈ E} J_{ij} σ_i σ_j - ∑_i h_i σ_i` (Eq. (11), `eq:Ising`).
* `Papers.arxiv_2503_07720.factorEdges` and `varDegree`: clause-triangle Ising edges and
  variable occurrence degrees.
* `Papers.arxiv_2503_07720.naeIsingHamiltonian`, `oneInThreeIsingHamiltonian`, and
  `oneInThreeRegularIsingHamiltonian`: problem Hamiltonians for positive `#NAE3SAT` and
  positive `#1-in-3SAT`.

## Main results

* `Papers.arxiv_2503_07720.groundStates_nae_eq_solutions`: setting `J_{ij} = -1` and `h_i = 0`
  maps ground states of `H_P` bijectively onto positive NAE3SAT solutions.
* `Papers.arxiv_2503_07720.groundStates_oneInThree_eq_solutions`: setting `J_{ij} = -1` and
  `h_i = -deg(i)` maps ground states bijectively onto positive 1-in-3SAT solutions for arbitrary
  positive 3-CNF formulas.
* `Papers.arxiv_2503_07720.groundStates_oneInThree_regular_eq_solutions`: on any `d`-variable-
  regular formula (`d ≥ 1`, including the cubic-graph ensemble with `d = 2`), constant `J_{ij} = -1`
  and `h_i = -1` maps ground states bijectively onto positive 1-in-3SAT solutions (and matches
  `h_i = +1` under the inverted spin convention `σ_i = 1 - 2 x_i`).
* `Papers.arxiv_2503_07720.counterexample_oneInThree_positive_field_sign` and
  `counterexample_oneInThree_irregular_constant_field`: concrete witnesses documenting the field
  sign convention (`h_i = -1` vs `+1` under `σ_i = 2 x_i - 1`) and regularity requirement.
-/

public section

namespace Papers.arxiv_2503_07720

open Cslib.Logic.PL Finset

/-! ### Positive 3-CNF formulas and Ising Hamiltonians -/

/-- A positive 3-variable clause `(v₁, v₂, v₃)` over `Fin n`. -/
@[ext]
structure Pos3Clause (n : ℕ) where
  /-- First variable index. -/
  v₁ : Fin n
  /-- Second variable index. -/
  v₂ : Fin n
  /-- Third variable index. -/
  v₃ : Fin n
  deriving DecidableEq

/-- Convert a positive 3-clause to a `Cslib.Logic.PL.Clause (Fin n)`. -/
def Pos3Clause.toClause {n : ℕ} (c : Pos3Clause n) : Clause (Fin n) :=
  [(c.v₁, true), (c.v₂, true), (c.v₃, true)]

/-- Convert a list of positive 3-clauses to a `Cslib.Logic.PL.CNF (Fin n)`. -/
def pos3ToCNF {n : ℕ} (φ : List (Pos3Clause n)) : CNF (Fin n) :=
  φ.map Pos3Clause.toClause

/-- Spin transformation `x_i ↦ σ_i = 2 x_i - 1 ∈ {-1, +1}` (`main.tex`, L239). -/
def spin (b : Bool) : ℝ :=
  if b then 1 else -1

@[simp] theorem spin_true : spin true = 1 := by rfl
@[simp] theorem spin_false : spin false = -1 := by rfl

/-- `spin b = 2 * (if b then 1 else 0) - 1`. -/
theorem spin_eq_two_mul_sub_one (b : Bool) :
    spin b = 2 * (if b then (1 : ℝ) else 0) - 1 := by
  cases b <;> norm_num

/-- Clause-triangle edge multiset `E` obtained by replacing each 3-clause with an
antiferromagnetic triangle (`main.tex`, L239–240). -/
def factorEdges {n : ℕ} (φ : List (Pos3Clause n)) : List (Fin n × Fin n) :=
  φ.flatMap fun c ↦ [(c.v₁, c.v₂), (c.v₂, c.v₃), (c.v₁, c.v₃)]

/-- Variable occurrence degree: number of times variable `i` appears across clauses of `φ`. -/
def varDegree {n : ℕ} (φ : List (Pos3Clause n)) (i : Fin n) : ℕ :=
  (φ.map fun c ↦
    (if c.v₁ = i then 1 else 0) +
    (if c.v₂ = i then 1 else 0) +
    (if c.v₃ = i then 1 else 0)).sum

/-- General Ising Hamiltonian `H_P(x) = -∑_{(i,j) ∈ E} J_{ij} σ_i σ_j - ∑_{i ∈ V} h_i σ_i`
(Eq. (11), `eq:Ising`). -/
def isingHamiltonian {n : ℕ} (edges : List (Fin n × Fin n))
    (J : Fin n × Fin n → ℝ) (h : Fin n → ℝ) (x : Fin n → Bool) : ℝ :=
  -(edges.map fun e ↦ J e * spin (x e.1) * spin (x e.2)).sum -
    ∑ i : Fin n, h i * spin (x i)

/-- Positive `#NAE3SAT` Ising Hamiltonian (`J_{ij} = -1`, `h_i = 0`, Eq. (11), L252). -/
def naeIsingHamiltonian {n : ℕ} (φ : List (Pos3Clause n)) : (Fin n → Bool) → ℝ :=
  isingHamiltonian (factorEdges φ) (fun _ ↦ -1) (fun _ ↦ 0)

/-- General positive `#1-in-3SAT` Ising Hamiltonian (`J_{ij} = -1`, `h_i = -deg(i)`). -/
def oneInThreeIsingHamiltonian {n : ℕ} (φ : List (Pos3Clause n)) : (Fin n → Bool) → ℝ :=
  isingHamiltonian (factorEdges φ) (fun _ ↦ -1) (fun i ↦ -(varDegree φ i : ℝ))

/-- Uniform-field positive `#1-in-3SAT` Ising Hamiltonian (`J_{ij} = -1`, `h_i = -1`). -/
def oneInThreeRegularIsingHamiltonian {n : ℕ} (φ : List (Pos3Clause n)) : (Fin n → Bool) → ℝ :=
  isingHamiltonian (factorEdges φ) (fun _ ↦ -1) (fun _ ↦ -1)

/-! ### Exact clause-level spin identities -/

private theorem list_map_add_sum {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map f).sum + (l.map g).sum = (l.map fun a ↦ f a + g a).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ← ih]
    ring

private theorem list_map_div_sum {α : Type*} (l : List α) (f : α → ℝ) (d : ℝ) :
    (l.map fun a ↦ f a / d).sum = (l.map f).sum / d := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih, add_div]

private theorem pos3ToCNF_eq_flatMap {n : ℕ} (φ : List (Pos3Clause n)) :
    pos3ToCNF φ = φ.flatMap fun c ↦ [c.toClause] := by
  induction φ with
  | nil => rfl
  | cons c t ih =>
    simpa [pos3ToCNF] using ih

private theorem nae_clause_eval_iff {n : ℕ} (c : Pos3Clause n) (x : Fin n → Bool) :
    CNF.evalNAE x [c.toClause] = true ↔
      ¬ (x c.v₁ = x c.v₂ ∧ x c.v₂ = x c.v₃) := by
  have haux (b₁ b₂ b₃ : Bool) :
      ((b₁ || b₂ || b₃) && (!b₁ || !b₂ || !b₃)) = true ↔ ¬ (b₁ = b₂ ∧ b₂ = b₃) := by
    cases b₁ <;> cases b₂ <;> cases b₃ <;> decide
  simpa [CNF.evalNAE, CNF.eval_cons, CNF.eval_nil, Pos3Clause.toClause, Clause.eval_cons,
    Clause.eval_nil, Literal.eval_mk, Bool.or_assoc] using haux (x c.v₁) (x c.v₂) (x c.v₃)

private theorem one_clause_eval_iff {n : ℕ} (c : Pos3Clause n) (x : Fin n → Bool) :
    Clause.evalOne x c.toClause = true ↔
      spin (x c.v₁) + spin (x c.v₂) + spin (x c.v₃) = -1 := by
  have haux (b₁ b₂ b₃ : Bool) :
      [b₁, b₂, b₃].countP id = 1 ↔ spin b₁ + spin b₂ + spin b₃ = -1 := by
    cases b₁ <;> cases b₂ <;> cases b₃ <;> norm_num [spin]
  simpa [Clause.evalOne_eq_true_iff, Pos3Clause.toClause, List.countP_cons, List.countP_nil,
    Literal.eval_mk] using haux (x c.v₁) (x c.v₂) (x c.v₃)

private theorem nae_triangle_ge (b₁ b₂ b₃ : Bool) :
    -1 ≤ spin b₁ * spin b₂ + spin b₂ * spin b₃ + spin b₁ * spin b₃ := by
  cases b₁ <;> cases b₂ <;> cases b₃ <;> norm_num

private theorem nae_triangle_eq_iff (b₁ b₂ b₃ : Bool) :
    spin b₁ * spin b₂ + spin b₂ * spin b₃ + spin b₁ * spin b₃ = -1 ↔
      ¬ (b₁ = b₂ ∧ b₂ = b₃) := by
  cases b₁ <;> cases b₂ <;> cases b₃ <;> norm_num

private theorem one_triangle_ge (b₁ b₂ b₃ : Bool) :
    -2 ≤ spin b₁ * spin b₂ + spin b₂ * spin b₃ + spin b₁ * spin b₃ +
      (spin b₁ + spin b₂ + spin b₃) := by
  cases b₁ <;> cases b₂ <;> cases b₃ <;> norm_num

private theorem one_triangle_eq_iff (b₁ b₂ b₃ : Bool) :
    spin b₁ * spin b₂ + spin b₂ * spin b₃ + spin b₁ * spin b₃ +
      (spin b₁ + spin b₂ + spin b₃) = -2 ↔
      spin b₁ + spin b₂ + spin b₃ = -1 := by
  cases b₁ <;> cases b₂ <;> cases b₃ <;> norm_num

private theorem one_triangle_scaled_ge {d : ℝ} (hd : 1 ≤ d) (b₁ b₂ b₃ : Bool) :
    -(1 + 1 / d) ≤ spin b₁ * spin b₂ + spin b₂ * spin b₃ + spin b₁ * spin b₃ +
      (spin b₁ + spin b₂ + spin b₃) / d := by
  have hdpos : 0 < d := by linarith
  have hinv_pos : 0 < 1 / d := one_div_pos.mpr hdpos
  have hinv_le : 1 / d ≤ 1 := div_le_one_of_le₀ hd hdpos.le
  cases b₁ <;> cases b₂ <;> cases b₃ <;> simp only [spin_true, spin_false] <;>
    ring_nf <;> linarith [show d⁻¹ = 1 / d from (one_div d).symm]

private theorem one_triangle_scaled_eq_iff {d : ℝ} (hd : 1 ≤ d) (b₁ b₂ b₃ : Bool) :
    spin b₁ * spin b₂ + spin b₂ * spin b₃ + spin b₁ * spin b₃ +
      (spin b₁ + spin b₂ + spin b₃) / d = -(1 + 1 / d) ↔
      spin b₁ + spin b₂ + spin b₃ = -1 := by
  have hdpos : 0 < d := by linarith
  have hinv_pos : 0 < 1 / d := one_div_pos.mpr hdpos
  have hinv_le : 1 / d ≤ 1 := div_le_one_of_le₀ hd hdpos.le
  have hinv_eq : d⁻¹ = 1 / d := (one_div d).symm
  cases b₁ <;> cases b₂ <;> cases b₃ <;> simp only [spin_true, spin_false]
  · constructor <;> intro h
    · exfalso; ring_nf at h; linarith
    · exfalso; norm_num at h
  · constructor <;> intro _ <;> ring
  · constructor <;> intro _ <;> ring
  · constructor <;> intro h
    · exfalso; ring_nf at h; linarith
    · exfalso; norm_num at h
  · constructor <;> intro _ <;> ring
  · constructor <;> intro h
    · exfalso; ring_nf at h; linarith
    · exfalso; norm_num at h
  · constructor <;> intro h
    · exfalso; ring_nf at h; linarith
    · exfalso; norm_num at h
  · constructor <;> intro h
    · exfalso; ring_nf at h; linarith
    · exfalso; norm_num at h

private theorem factorEdges_sum {n : ℕ} (φ : List (Pos3Clause n)) (x : Fin n → Bool) :
    -((factorEdges φ).map fun e ↦ (-1 : ℝ) * spin (x e.1) * spin (x e.2)).sum =
      (φ.map fun c ↦
        spin (x c.v₁) * spin (x c.v₂) +
        spin (x c.v₂) * spin (x c.v₃) +
        spin (x c.v₁) * spin (x c.v₃)).sum := by
  induction φ with
  | nil => simp [factorEdges]
  | cons c t ih =>
    simp only [factorEdges, List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, neg_add, ← ih]
    ring

private theorem varDegree_cons {n : ℕ} (c : Pos3Clause n) (t : List (Pos3Clause n)) (i : Fin n) :
    varDegree (c :: t) i =
      (if c.v₁ = i then 1 else 0) + (if c.v₂ = i then 1 else 0) +
        (if c.v₃ = i then 1 else 0) + varDegree t i := by
  rfl

private theorem sum_varDegree_mul_spin {n : ℕ} (φ : List (Pos3Clause n)) (x : Fin n → Bool) :
    ∑ i : Fin n, (varDegree φ i : ℝ) * spin (x i) =
      (φ.map fun c ↦ spin (x c.v₁) + spin (x c.v₂) + spin (x c.v₃)).sum := by
  induction φ with
  | nil =>
    simp [varDegree]
  | cons c t ih =>
    simp only [varDegree_cons, Nat.cast_add, add_mul, Finset.sum_add_distrib, List.map_cons,
      List.sum_cons, ih]
    congr 1
    have hind (v : Fin n) :
        ∑ i : Fin n, ((if v = i then (1 : ℕ) else 0 : ℕ) : ℝ) * spin (x i) = spin (x v) := by
      rw [Finset.sum_eq_single v]
      · simp
      · intro i _ hne
        simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [hind]

private theorem list_sum_ge_mul_length {α : Type*} (l : List α) (f : α → ℝ) (m : ℝ)
    (hle : ∀ a ∈ l, m ≤ f a) :
    (l.length : ℝ) * m ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, List.map_cons,
      List.sum_cons]
    have ha := hle a (List.mem_cons_self ..)
    have ht := ih fun b hb ↦ hle b (List.mem_cons_of_mem _ hb)
    linarith

private theorem list_sum_eq_mul_length_iff {α : Type*} (l : List α) (f : α → ℝ) (m : ℝ)
    (hle : ∀ a ∈ l, m ≤ f a) :
    (l.map f).sum = (l.length : ℝ) * m ↔ ∀ a ∈ l, f a = m := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul,
      one_mul, List.mem_cons, forall_eq_or_imp]
    have ha := hle a (List.mem_cons_self ..)
    have ht_ge := list_sum_ge_mul_length t f m fun b hb ↦ hle b (List.mem_cons_of_mem _ hb)
    constructor
    · intro heq
      have hfa : f a = m := by linarith
      have htsum : (t.map f).sum = (t.length : ℝ) * m := by linarith
      exact ⟨hfa, (ih fun b hb ↦ hle b (List.mem_cons_of_mem _ hb)).mp htsum⟩
    · rintro ⟨hfa, htail⟩
      have htsum := (ih fun b hb ↦ hle b (List.mem_cons_of_mem _ hb)).mpr htail
      linarith

/-! ### Positive `#NAE3SAT` Ising ground-state bijection (Eq. (11), L252) -/

/-- Lower bound `H_P^{NAE}(x) ≥ -m` for every assignment `x`. -/
theorem naeIsingHamiltonian_ge {n : ℕ} (φ : List (Pos3Clause n)) (x : Fin n → Bool) :
    -(φ.length : ℝ) ≤ naeIsingHamiltonian φ x := by
  unfold naeIsingHamiltonian isingHamiltonian
  simp only [zero_mul, Finset.sum_const_zero, sub_zero, factorEdges_sum]
  have h := list_sum_ge_mul_length φ
    (fun c ↦ spin (x c.v₁) * spin (x c.v₂) + spin (x c.v₂) * spin (x c.v₃) +
      spin (x c.v₁) * spin (x c.v₃))
    (-1) (fun c _ ↦ nae_triangle_ge (x c.v₁) (x c.v₂) (x c.v₃))
  linarith

/-- Exact energy characterization: `H_P^{NAE}(x) = -m` iff `x` satisfies positive NAE3SAT. -/
theorem naeIsingHamiltonian_eq_neg_length_iff {n : ℕ} (φ : List (Pos3Clause n))
    (x : Fin n → Bool) :
    naeIsingHamiltonian φ x = -(φ.length : ℝ) ↔ (pos3ToCNF φ).evalNAE x = true := by
  unfold naeIsingHamiltonian isingHamiltonian
  simp only [zero_mul, Finset.sum_const_zero, sub_zero, factorEdges_sum]
  have hsum := list_sum_eq_mul_length_iff φ
    (fun c ↦ spin (x c.v₁) * spin (x c.v₂) + spin (x c.v₂) * spin (x c.v₃) +
      spin (x c.v₁) * spin (x c.v₃))
    (-1) (fun c _ ↦ nae_triangle_ge (x c.v₁) (x c.v₂) (x c.v₃))
  rw [show -(φ.length : ℝ) = (φ.length : ℝ) * (-1) by ring, hsum,
    pos3ToCNF_eq_flatMap, CNF.evalNAE_flatMap_eq_true_iff]
  refine forall₂_congr fun c _ ↦ ?_
  rw [nae_triangle_eq_iff, nae_clause_eval_iff]

/-- **Exact `#NAE3SAT` ground-state mapping** (`main.tex`, Sec. 5, Eq. (11), L252): for any
satisfiable positive NAE3SAT formula `φ`, the ground states of `H_P` with `J_{ij} = -1` and
`h_i = 0` are precisely the NAE3SAT solutions of `φ`. -/
theorem groundStates_nae_eq_solutions {n : ℕ} (φ : List (Pos3Clause n))
    (hsat : (pos3ToCNF φ).NAESatisfiable) :
    groundStates (naeIsingHamiltonian φ) =
      Finset.univ.filter fun x : Fin n → Bool ↦ (pos3ToCNF φ).evalNAE x = true := by
  obtain ⟨x₀, hx₀⟩ := hsat
  have hmin : naeIsingHamiltonian φ x₀ = -(φ.length : ℝ) :=
    (naeIsingHamiltonian_eq_neg_length_iff φ x₀).mpr hx₀
  ext x
  rw [mem_groundStates_iff, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, ← naeIsingHamiltonian_eq_neg_length_iff]
  constructor
  · intro h
    exact le_antisymm (by simpa [hmin] using h x₀) (naeIsingHamiltonian_ge φ x)
  · intro heq y
    rw [heq]
    exact naeIsingHamiltonian_ge φ y

/-! ### Positive `#1-in-3SAT` Ising ground-state bijections (Eq. (11), L252 & L254) -/

private theorem oneInThreeIsingHamiltonian_rewrite {n : ℕ} (φ : List (Pos3Clause n))
    (x : Fin n → Bool) :
    oneInThreeIsingHamiltonian φ x =
      (φ.map fun c ↦
        spin (x c.v₁) * spin (x c.v₂) + spin (x c.v₂) * spin (x c.v₃) +
          spin (x c.v₁) * spin (x c.v₃) +
          (spin (x c.v₁) + spin (x c.v₂) + spin (x c.v₃))).sum := by
  unfold oneInThreeIsingHamiltonian isingHamiltonian
  rw [factorEdges_sum]
  have hfield : -∑ i : Fin n, (-(varDegree φ i : ℝ)) * spin (x i) =
      (φ.map fun c ↦ spin (x c.v₁) + spin (x c.v₂) + spin (x c.v₃)).sum := by
    rw [← sum_varDegree_mul_spin]
    simp [Finset.sum_neg_distrib]
  rw [sub_eq_add_neg, hfield, list_map_add_sum]

/-- Lower bound `H_P^{1-in-3}(x) ≥ -2 m` for the degree-weighted longitudinal field
`h_i = -deg(i)`. -/
theorem oneInThreeIsingHamiltonian_ge {n : ℕ} (φ : List (Pos3Clause n)) (x : Fin n → Bool) :
    -(2 * (φ.length : ℝ)) ≤ oneInThreeIsingHamiltonian φ x := by
  rw [oneInThreeIsingHamiltonian_rewrite]
  have h := list_sum_ge_mul_length φ _ (-2) (fun c _ ↦ one_triangle_ge (x c.v₁) (x c.v₂) (x c.v₃))
  linarith

/-- Exact energy characterization for general positive `#1-in-3SAT`:
`H_P^{1-in-3}(x) = -2 m` iff `x` satisfies positive 1-in-3SAT. -/
theorem oneInThreeIsingHamiltonian_eq_iff {n : ℕ} (φ : List (Pos3Clause n))
    (x : Fin n → Bool) :
    oneInThreeIsingHamiltonian φ x = -(2 * (φ.length : ℝ)) ↔
      (pos3ToCNF φ).evalOne x = true := by
  rw [oneInThreeIsingHamiltonian_rewrite,
    show -(2 * (φ.length : ℝ)) = (φ.length : ℝ) * (-2) by ring,
    list_sum_eq_mul_length_iff φ _ (-2) (fun c _ ↦ one_triangle_ge (x c.v₁) (x c.v₂) (x c.v₃)),
    pos3ToCNF, CNF.evalOne_eq_true_iff]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun c _ ↦ ?_
  rw [one_triangle_eq_iff, one_clause_eval_iff]

/-- **General `#1-in-3SAT` ground-state mapping**: for any satisfiable positive 1-in-3SAT formula,
setting `J_{ij} = -1` and `h_i = -deg(i)` maps ground states bijectively onto 1-in-3SAT
solutions. -/
theorem groundStates_oneInThree_eq_solutions {n : ℕ} (φ : List (Pos3Clause n))
    (hsat : (pos3ToCNF φ).OneSatisfiable) :
    groundStates (oneInThreeIsingHamiltonian φ) =
      Finset.univ.filter fun x : Fin n → Bool ↦ (pos3ToCNF φ).evalOne x = true := by
  obtain ⟨x₀, hx₀⟩ := hsat
  have hmin : oneInThreeIsingHamiltonian φ x₀ = -(2 * (φ.length : ℝ)) :=
    (oneInThreeIsingHamiltonian_eq_iff φ x₀).mpr hx₀
  ext x
  rw [mem_groundStates_iff, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, ← oneInThreeIsingHamiltonian_eq_iff]
  constructor
  · intro h
    exact le_antisymm (by simpa [hmin] using h x₀) (oneInThreeIsingHamiltonian_ge φ x)
  · intro heq y
    rw [heq]
    exact oneInThreeIsingHamiltonian_ge φ y

private theorem regular_field_rewrite {n d : ℕ} (hd : 0 < d) (φ : List (Pos3Clause n))
    (hreg : ∀ i : Fin n, varDegree φ i = d) (x : Fin n → Bool) :
    oneInThreeRegularIsingHamiltonian φ x =
      (φ.map fun c ↦
        spin (x c.v₁) * spin (x c.v₂) + spin (x c.v₂) * spin (x c.v₃) +
          spin (x c.v₁) * spin (x c.v₃) +
          (spin (x c.v₁) + spin (x c.v₂) + spin (x c.v₃)) / (d : ℝ)).sum := by
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hdeg : (d : ℝ) * ∑ i : Fin n, spin (x i) =
      (φ.map fun c ↦ spin (x c.v₁) + spin (x c.v₂) + spin (x c.v₃)).sum := by
    rw [Finset.mul_sum, ← sum_varDegree_mul_spin]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [hreg i]
  have hfield : ∑ i : Fin n, spin (x i) =
      (φ.map fun c ↦ (spin (x c.v₁) + spin (x c.v₂) + spin (x c.v₃)) / (d : ℝ)).sum := by
    rw [list_map_div_sum, ← hdeg, mul_div_cancel_left₀ _ hdR]
  unfold oneInThreeRegularIsingHamiltonian isingHamiltonian
  rw [factorEdges_sum]
  have hneg : -∑ i : Fin n, (-1 : ℝ) * spin (x i) = ∑ i : Fin n, spin (x i) := by
    simp [Finset.sum_neg_distrib]
  rw [sub_eq_add_neg, hneg, hfield, list_map_add_sum]

/-- **Uniform-field `#1-in-3SAT` ground-state mapping on regular factor graphs** (`main.tex`,
Sec. 5, Eq. (11), L252–254): when every variable occurs in the same number `d ≥ 1` of clauses
(including `d = 2` for the cubic-graph ensemble of L254), constant `J_{ij} = -1` and `h_i = -1`
gives an exact bijection between ground states and positive 1-in-3SAT solutions. -/
theorem groundStates_oneInThree_regular_eq_solutions {n d : ℕ} (hd : 0 < d)
    (φ : List (Pos3Clause n)) (hreg : ∀ i : Fin n, varDegree φ i = d)
    (hsat : (pos3ToCNF φ).OneSatisfiable) :
    groundStates (oneInThreeRegularIsingHamiltonian φ) =
      Finset.univ.filter fun x : Fin n → Bool ↦ (pos3ToCNF φ).evalOne x = true := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hge : ∀ x : Fin n → Bool,
      (φ.length : ℝ) * (-(1 + 1 / (d : ℝ))) ≤ oneInThreeRegularIsingHamiltonian φ x := fun x ↦ by
    rw [regular_field_rewrite hd φ hreg x]
    exact list_sum_ge_mul_length φ _ (-(1 + 1 / (d : ℝ)))
      fun c _ ↦ one_triangle_scaled_ge hd1 (x c.v₁) (x c.v₂) (x c.v₃)
  have heq_iff : ∀ x : Fin n → Bool,
      oneInThreeRegularIsingHamiltonian φ x = (φ.length : ℝ) * (-(1 + 1 / (d : ℝ))) ↔
        (pos3ToCNF φ).evalOne x = true := fun x ↦ by
    rw [regular_field_rewrite hd φ hreg x,
      list_sum_eq_mul_length_iff φ _ (-(1 + 1 / (d : ℝ)))
        (fun c _ ↦ one_triangle_scaled_ge hd1 (x c.v₁) (x c.v₂) (x c.v₃)),
      pos3ToCNF, CNF.evalOne_eq_true_iff]
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine forall₂_congr fun c _ ↦ ?_
    rw [one_triangle_scaled_eq_iff hd1, one_clause_eval_iff]
  obtain ⟨x₀, hx₀⟩ := hsat
  have hmin := (heq_iff x₀).mpr hx₀
  ext x
  rw [mem_groundStates_iff, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, ← heq_iff]
  constructor
  · intro h
    exact le_antisymm (by simpa [hmin] using h x₀) (hge x)
  · intro heq y
    rw [heq]
    exact hge y

/-- Equivalence with the inverted spin convention `σ̃_i = 1 - 2 x_i = -σ_i`: replacing `σ_i` by
`-σ_i` in Eq. (11) leaves `J_{ij} σ_i σ_j` invariant and flips the sign of `h_i`, so `h_i = +1`
under `σ̃_i = 1 - 2 x_i` coincides identically with `h_i = -1` under `σ_i = 2 x_i - 1`. -/
theorem isingHamiltonian_inverted_spin_eq {n : ℕ} (edges : List (Fin n × Fin n))
    (J : Fin n × Fin n → ℝ) (h : Fin n → ℝ) (x : Fin n → Bool) :
    -(edges.map fun e ↦ J e * (-spin (x e.1)) * (-spin (x e.2))).sum -
      ∑ i : Fin n, h i * (-spin (x i)) =
    isingHamiltonian edges J (fun i ↦ -h i) x := by
  unfold isingHamiltonian
  congr 1
  · congr 1
    induction edges with
    | nil => rfl
    | cons e t ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring
  · refine Finset.sum_congr rfl fun i _ ↦ by ring

/-! ### Formalization-note counterexamples (literal Eq. (11), L250–252) and `K₄` witness -/

/-- **Counterexample to literal `h_i = +1` under `σ_i = 2 x_i - 1` (`main.tex`, L239 & L250–252)**:
for the single positive 1-in-3SAT clause `(x₀, x₁, x₂)`, under `σ_i = 2 x_i - 1` and Eq. (11) with
`J_{ij} = -1` and `h_i = +1`, the valid 1-in-3SAT solution `(1, 0, 0)` has energy `0`, whereas the
non-solution `(1, 1, 0)` (a 2-in-3SAT assignment) has strictly lower energy `-2 < 0`. -/
theorem counterexample_oneInThree_positive_field_sign :
    let φ : List (Pos3Clause 3) := [⟨0, 1, 2⟩]
    let H : (Fin 3 → Bool) → ℝ := isingHamiltonian (factorEdges φ) (fun _ ↦ -1) (fun _ ↦ 1)
    let xSol : Fin 3 → Bool := fun i ↦ decide (i = 0)
    let xTwo : Fin 3 → Bool := fun i ↦ decide (i ≠ 2)
    (pos3ToCNF φ).evalOne xSol = true ∧
    (pos3ToCNF φ).evalOne xTwo = false ∧
    H xTwo < H xSol ∧
    xSol ∉ groundStates H := by
  intro φ H xSol xTwo
  have hsol : (pos3ToCNF φ).evalOne xSol = true := by decide
  have htwo : (pos3ToCNF φ).evalOne xTwo = false := by decide
  have hE_sol : H xSol = 0 := by
    simp only [H, isingHamiltonian, factorEdges, φ, xSol, Fin.sum_univ_three, spin,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    norm_num
  have hE_two : H xTwo = -2 := by
    simp only [H, isingHamiltonian, factorEdges, φ, xTwo, Fin.sum_univ_three, spin,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    norm_num
  have hlt : H xTwo < H xSol := by linarith
  have hnot : xSol ∉ groundStates H := by
    rw [mem_groundStates_iff]
    intro hall
    linarith [hall xTwo]
  exact ⟨hsol, htwo, hlt, hnot⟩

/-- **Counterexample to uniform field `h_i = -1` on irregular formulas (`main.tex`, L252)**:
for the two-clause formula `(x₀, x₁, x₂) ∧ (x₀, x₃, x₄)` where `deg(x₀) = 2` while
`deg(x₁) = ⋯ = deg(x₄) = 1`, both `x₁ = (1, 0, 0, 0, 0)` and `x₂ = (0, 1, 0, 1, 0)` are valid
1-in-3SAT solutions, yet under constant `h_i = -1` they have energies `-5` and `-3`, so `x₂` is
not a ground state. -/
theorem counterexample_oneInThree_irregular_constant_field :
    let φ : List (Pos3Clause 5) := [⟨0, 1, 2⟩, ⟨0, 3, 4⟩]
    let H : (Fin 5 → Bool) → ℝ := oneInThreeRegularIsingHamiltonian φ
    let x₁ : Fin 5 → Bool := fun i ↦ decide (i = 0)
    let x₂ : Fin 5 → Bool := fun i ↦ decide (i = 1 ∨ i = 3)
    (pos3ToCNF φ).evalOne x₁ = true ∧
    (pos3ToCNF φ).evalOne x₂ = true ∧
    H x₁ < H x₂ ∧
    x₂ ∉ groundStates H := by
  intro φ H x₁ x₂
  have h1 : (pos3ToCNF φ).evalOne x₁ = true := by decide
  have h2 : (pos3ToCNF φ).evalOne x₂ = true := by decide
  have hE1 : H x₁ = -5 := by
    simp only [H, oneInThreeRegularIsingHamiltonian, isingHamiltonian, factorEdges, φ, x₁,
      Fin.sum_univ_five, spin, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    norm_num
  have hE2 : H x₂ = -3 := by
    simp only [H, oneInThreeRegularIsingHamiltonian, isingHamiltonian, factorEdges, φ, x₂,
      Fin.sum_univ_five, spin, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    norm_num
  have hlt : H x₁ < H x₂ := by linarith
  have hnot : x₂ ∉ groundStates H := by
    rw [mem_groundStates_iff]
    intro hall
    linarith [hall x₁]
  exact ⟨h1, h2, hlt, hnot⟩

/-- Non-degenerate cubic-graph (`K₄`, 4 clauses, 6 edge-variables, `d = 2`-regular) witness of
`groundStates_oneInThree_regular_eq_solutions` and `groundStates_nae_eq_solutions`: the 6 edges
`e₀=AB, e₁=AC, e₂=AD, e₃=BC, e₄=BD, e₅=CD` have exact `#1-in-3SAT = 3` (the 3 perfect matchings
of `K₄`) and exact `#NAE3SAT = 18` (the 3 matchings, 12 paths `P₄`, and 3 cycles `C₄`). -/
theorem witness_k4_cubic_oneInThree_and_nae :
    let φ : List (Pos3Clause 6) :=
      [⟨0, 1, 2⟩, ⟨0, 3, 4⟩, ⟨1, 3, 5⟩, ⟨2, 4, 5⟩]
    (∀ i : Fin 6, varDegree φ i = 2) ∧
    (groundStates (oneInThreeRegularIsingHamiltonian φ)).card = 3 ∧
    (groundStates (naeIsingHamiltonian φ)).card = 18 := by
  intro φ
  have hreg : ∀ i : Fin 6, varDegree φ i = 2 := by
    intro i; fin_cases i <;> decide
  have hsat1 : (pos3ToCNF φ).OneSatisfiable :=
    ⟨fun i ↦ decide (i = 0 ∨ i = 5), by decide⟩
  have hsatNAE : (pos3ToCNF φ).NAESatisfiable :=
    ⟨fun i ↦ decide (i = 0 ∨ i = 5), by decide⟩
  rw [groundStates_oneInThree_regular_eq_solutions (by decide : 0 < 2) φ hreg hsat1,
    groundStates_nae_eq_solutions φ hsatNAE]
  exact ⟨hreg, by decide, by decide⟩

end Papers.arxiv_2503_07720
