module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex B. Grilo, Álvaro Yángüez, "Quantum
   pseudoresources imply cryptography", arXiv:2504.15025, https://arxiv.org/abs/2504.15025, DOI:
   https://doi.org/10.62056/ahbngyl7s. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_15025.QuantumCrypto
public import Papers.arxiv_2504_15025.RelativeEntropyResource

/-!
# Quantum Resource Theories and Pseudoresources (`arXiv:2504.15025`, §4)

This module formalizes Section 4 of `arXiv:2504.15025` together with shared circuit-swapping and
bipartite-reindexing helpers used in Section 5:
* `exists_pos_polynomial_bound_of_computable_unary`, `traceDistance_reindex`,
  `unflattenBipartite`, `flattenBipartite`, and `swapGates` / `sum_diag_append_swapGates`.
* `QuantumResourceTheory` (`main.tex:540–556`) and `Pseudoresource` (Definition `def:PR`,
  `main.tex:574–591`).
* **Theorem `th:PREFI`** (`pseudoresource_implies_epfi`,
  `pseudoresource_implies_epfi_of_polylog_dim`, `main.tex:601–617`): any `η`-gap pseudoresource
  with `η ≥ 2 + 1/poly` and `κ = polylog(d)` yields an `EPFIPair` and a keyed canonical quantum
  commitment scheme (`pseudoresource_implies_quantum_commitment`).
-/

public section

namespace Papers.arxiv_2504_15025

open Matrix Finset Cslib.Quantum Cslib.Crypto Turing.MultiTapeTM Filter
open scoped MatrixOrder ComplexOrder Kronecker NNReal Topology

section Helpers

/-! ### Polynomial bounds, trace-distance reindexing, binary entropy bound, and wire swapping -/

/-- Any unary-to-unary polynomial-time computable function `f : ℕ → ℕ` is upper-bounded by a
strictly positive polynomial `p : Polynomial ℕ`. -/
theorem exists_pos_polynomial_bound_of_computable_unary {f : ℕ → ℕ}
    (hf : ComputableInPolyTime f encUnary encUnary) :
    ∃ p : Polynomial ℕ, (∀ lam, 0 < p.eval lam) ∧ ∀ lam, f lam ≤ p.eval lam := by
  obtain ⟨c, d, hcd⟩ := hf.polyBounded_length.exists_le
  refine ⟨Polynomial.C c * (Polynomial.X + Polynomial.C 1) ^ d + Polynomial.C 1, ?_, ?_⟩
  · intro lam
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X]
    omega
  · intro lam
    have h := hcd lam
    simp only [encUnary_apply, List.length_replicate] at h
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X]
    omega

/-- Trace distance is invariant under simultaneous basis reindexing `Matrix.reindex e e`. -/
theorem traceDistance_reindex {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (ρ σ : Matrix α α ℂ) :
    traceDistance (Matrix.reindex e e ρ) (Matrix.reindex e e σ) = traceDistance ρ σ := by
  let V : Matrix β α ℂ := Matrix.of fun y x => if e x = y then 1 else 0
  have hVtV : Vᴴ * V = 1 := by
    ext x₁ x₂
    simp only [Matrix.mul_apply, conjTranspose_apply, V, of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e x₁)]
    · by_cases h : x₁ = x₂
      · subst h; simp
      · have hne : e x₂ ≠ e x₁ := fun h' => h (e.injective h'.symm)
        simp [h, hne]
    · intro y _ hne; simp [Ne.symm hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hreidx : ∀ M : Matrix α α ℂ, Matrix.reindex e e M = V * M * Vᴴ := by
    intro M; ext y₁ y₂
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply,
      conjTranspose_apply, V, of_apply]
    rw [Finset.sum_eq_single (e.symm y₂)]
    · rw [Finset.sum_eq_single (e.symm y₁)]
      · simp
      · intro x _ hne
        have : e x ≠ y₁ := fun h => hne (by rw [← h, e.symm_apply_apply])
        simp [this]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro x _ hne
      have : e x ≠ y₂ := fun h => hne (by rw [← h, e.symm_apply_apply])
      simp [this]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hreidx ρ, hreidx σ, traceDistance, traceDistance, ← Matrix.sub_mul, ← Matrix.mul_sub,
    Matrix.traceNorm_isometry_conj hVtV]

/-- Unflatten a flat `(nA + nB)`-qubit matrix into a bipartite matrix on
`(Fin nA → Bool) × (Fin nB → Bool)`. -/
@[expose] noncomputable def unflattenBipartite (nA nB : ℕ)
    (ρ : Matrix (Fin (nA + nB) → Bool) (Fin (nA + nB) → Bool) ℂ) :
    Matrix ((Fin nA → Bool) × (Fin nB → Bool)) ((Fin nA → Bool) × (Fin nB → Bool)) ℂ :=
  Matrix.reindex (bitAppendEquiv nA nB).symm (bitAppendEquiv nA nB).symm ρ

theorem unflattenBipartite_apply {nA nB : ℕ}
    (ρ : Matrix (Fin (nA + nB) → Bool) (Fin (nA + nB) → Bool) ℂ)
    (p q : (Fin nA → Bool) × (Fin nB → Bool)) :
    unflattenBipartite nA nB ρ p q = ρ (bitAppend p.1 p.2) (bitAppend q.1 q.2) := by
  rfl

/-- Flatten a bipartite matrix on `(Fin nA → Bool) × (Fin nB → Bool)` onto `Fin (nA + nB) → Bool`.
-/
@[expose] noncomputable def flattenBipartite (nA nB : ℕ)
    (ρ : Matrix ((Fin nA → Bool) × (Fin nB → Bool)) ((Fin nA → Bool) × (Fin nB → Bool)) ℂ) :
    Matrix (Fin (nA + nB) → Bool) (Fin (nA + nB) → Bool) ℂ :=
  Matrix.reindex (bitAppendEquiv nA nB) (bitAppendEquiv nA nB) ρ

theorem flattenBipartite_apply {nA nB : ℕ}
    (ρ : Matrix ((Fin nA → Bool) × (Fin nB → Bool)) ((Fin nA → Bool) × (Fin nB → Bool)) ℂ)
    (x y : Fin (nA + nB) → Bool) :
    flattenBipartite nA nB ρ x y =
      ρ ((bitAppendEquiv nA nB).symm x) ((bitAppendEquiv nA nB).symm y) := by
  rfl

theorem flattenBipartite_eq_reindex {nA nB : ℕ}
    (ρ : Matrix ((Fin nA → Bool) × (Fin nB → Bool)) ((Fin nA → Bool) × (Fin nB → Bool)) ℂ) :
    flattenBipartite nA nB ρ =
      Matrix.reindex (bitAppendEquiv nA nB) (bitAppendEquiv nA nB) ρ := by
  rfl

theorem flattenBipartite_unflattenBipartite {nA nB : ℕ}
    (ρ : Matrix (Fin (nA + nB) → Bool) (Fin (nA + nB) → Bool) ℂ) :
    flattenBipartite nA nB (unflattenBipartite nA nB ρ) = ρ := by
  ext x y
  simp [flattenBipartite, unflattenBipartite, Matrix.reindex_apply, Matrix.submatrix_apply]

theorem unflattenBipartite_flattenBipartite {nA nB : ℕ}
    (ρ : Matrix ((Fin nA → Bool) × (Fin nB → Bool)) ((Fin nA → Bool) × (Fin nB → Bool)) ℂ) :
    unflattenBipartite nA nB (flattenBipartite nA nB ρ) = ρ := by
  ext x y
  simp [flattenBipartite, unflattenBipartite, Matrix.reindex_apply, Matrix.submatrix_apply]

theorem isDensityMatrix_unflattenBipartite {nA nB : ℕ}
    {ρ : Matrix (Fin (nA + nB) → Bool) (Fin (nA + nB) → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (unflattenBipartite nA nB ρ) :=
  isDensityMatrix_reindex _ hρ

theorem traceDistance_unflattenBipartite {nA nB : ℕ}
    (ρ σ : Matrix (Fin (nA + nB) → Bool) (Fin (nA + nB) → Bool) ℂ) :
    traceDistance (unflattenBipartite nA nB ρ) (unflattenBipartite nA nB σ) =
      traceDistance ρ σ :=
  traceDistance_reindex (bitAppendEquiv nA nB).symm ρ σ

/-- Gate list swapping wire `0` and wire `t` using three CNOT gates (empty if `t = 0`). -/
@[expose] def swapGates (t : ℕ) : List GateCode :=
  if t = 0 then [] else [(false, 0, [t]), (false, t, [0]), (false, 0, [t])]

theorem swapGates_length_le (t : ℕ) : (swapGates t).length ≤ 3 := by
  unfold swapGates; split_ifs <;> simp

theorem swapGates_wellFormed {N t : ℕ} (h0 : 0 < N) (ht : t < N) :
    ∀ g ∈ swapGates t, GateCode.WellFormed N g := by
  intro g hg
  unfold swapGates at hg
  split_ifs at hg with h
  · simp at hg
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;>
      simp [GateCode.WellFormed, h0, ht, h, Ne.symm h]

/-- Unitary action of `swapGates t` on computational basis states: swaps qubit `0` and qubit `t`. -/
theorem eval_swapGates_ket {N t : ℕ} (h0 : 0 < N) (ht : t < N) (x : Fin N → Bool) :
    (Circuit.ofCodes N (swapGates t)).eval (ket x) =
      ket (x ∘ Equiv.swap ⟨0, h0⟩ ⟨t, ht⟩) := by
  by_cases h : t = 0
  · subst h
    simp only [swapGates, ↓reduceIte, Circuit.ofCodes_nil, Circuit.eval_nil, Equiv.swap_self]
    rfl
  · have hne : (⟨0, h0⟩ : Fin N) ≠ ⟨t, ht⟩ := by intro heq; exact h (congrArg Fin.val heq).symm
    obtain ⟨g₁, hg₁⟩ : ∃ g, GateCode.toPlacedGate? N (false, 0, [t]) = some g :=
      Option.isSome_iff_exists.mp (GateCode.isSome_toPlacedGate?_iff.mpr
        (by simp [GateCode.WellFormed, h0, ht, Ne.symm h]))
    obtain ⟨g₂, hg₂⟩ : ∃ g, GateCode.toPlacedGate? N (false, t, [0]) = some g :=
      Option.isSome_iff_exists.mp (GateCode.isSome_toPlacedGate?_iff.mpr
        (by simp [GateCode.WellFormed, h0, ht, h]))
    have hcodes : Circuit.ofCodes N (swapGates t) = [g₁, g₂, g₁] := by
      simp [swapGates, h, Circuit.ofCodes, hg₁, hg₂]
    rw [hcodes, Circuit.eval_cons, Circuit.eval_cons, Circuit.eval_cons, Circuit.eval_nil]
    have hstep1 : ∀ y : Fin N → Bool, g₁.eval (ket y) =
        ket (Function.update y ⟨0, h0⟩ (y ⟨0, h0⟩ ^^ y ⟨t, ht⟩)) := fun y => by
      rw [GateCode.eval_toPlacedGate_ket hg₁ h0 y]
      simp [List.getD_eq_getElem?_getD, ht]
    have hstep2 : ∀ y : Fin N → Bool, g₂.eval (ket y) =
        ket (Function.update y ⟨t, ht⟩ (y ⟨t, ht⟩ ^^ y ⟨0, h0⟩)) := fun y => by
      rw [GateCode.eval_toPlacedGate_ket hg₂ ht y]
      simp [List.getD_eq_getElem?_getD, h0]
    rw [hstep1, hstep2, hstep1]
    congr 1
    funext j
    by_cases hj0 : j = ⟨0, h0⟩
    · subst hj0
      simp only [Function.update_self, Function.update_of_ne hne,
        Function.update_of_ne (Ne.symm hne), Function.comp_apply, Equiv.swap_apply_left]
      cases x ⟨0, h0⟩ <;> cases x ⟨t, ht⟩ <;> rfl
    · by_cases hjt : j = ⟨t, ht⟩
      · subst hjt
        simp only [Function.update_of_ne (Ne.symm hne), Function.update_self,
          Function.comp_apply, Equiv.swap_apply_right]
        cases x ⟨0, h0⟩ <;> cases x ⟨t, ht⟩ <;> rfl
      · simp only [Function.update_of_ne hj0, Function.update_of_ne hjt, Function.comp_apply,
          Equiv.swap_apply_of_ne_of_ne hj0 hjt]

/-- Matrix entries of `swapGates t`: a permutation matrix swapping bit `0` and bit `t`. -/
theorem matrix_swapGates_apply {N t : ℕ} (h0 : 0 < N) (ht : t < N) (y x : Fin N → Bool) :
    (Circuit.matrix (Circuit.ofCodes N (swapGates t))).1 y x =
      if y = x ∘ Equiv.swap ⟨0, h0⟩ ⟨t, ht⟩ then 1 else 0 := by
  have hev := eval_swapGates_ket h0 ht x
  have hentry := congrArg (fun v : Qubits N => v.ofLp y) hev
  have hlhs : ((Circuit.ofCodes N (swapGates t)).eval (ket x)).ofLp y =
      (Circuit.matrix (Circuit.ofCodes N (swapGates t))).1 y x := by
    simp [Circuit.eval, mulVec, dotProduct]
  rw [hlhs, ket_apply] at hentry
  exact hentry

/-- Appending `swapGates t` to a circuit transfers the final wire-`0` measurement probability to
wire `t` of the original circuit. -/
theorem sum_diag_append_swapGates {N t : ℕ} (h0 : 0 < N) (ht : t < N)
    (gs : List GateCode) (ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    let U := (Circuit.matrix (Circuit.ofCodes N gs)).1
    let U' := (Circuit.matrix (Circuit.ofCodes N (gs ++ swapGates t))).1
    ∑ y ∈ Finset.univ.filter (fun y : Fin N → Bool => y ⟨0, h0⟩ = true),
        ((U' * ρ * U'ᴴ) y y).re =
      ∑ y ∈ Finset.univ.filter (fun y : Fin N → Bool => y ⟨t, ht⟩ = true),
        ((U * ρ * Uᴴ) y y).re := by
  intro U U'
  let S := (Circuit.matrix (Circuit.ofCodes N (swapGates t))).1
  let σ : Equiv.Perm (Fin N) := Equiv.swap ⟨0, h0⟩ ⟨t, ht⟩
  have hU' : U' = S * U := by
    change (Circuit.matrix (Circuit.ofCodes N (gs ++ swapGates t))).1 = _
    rw [Circuit.ofCodes_append, Circuit.matrix_append, MulMemClass.coe_mul]
  have hmat : U' * ρ * U'ᴴ = S * (U * ρ * Uᴴ) * Sᴴ := by
    rw [hU', conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hconj : ∀ (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (y : Fin N → Bool),
      (S * M * Sᴴ) y y = M (y ∘ σ) (y ∘ σ) := by
    intro M y
    have hinv : ∀ x : Fin N → Bool, y = x ∘ σ ↔ x = y ∘ σ := fun x => by
      constructor <;> (intro h; rw [h]; funext i; simp [σ])
    rw [Matrix.mul_apply]
    have hS : ∀ a b : Fin N → Bool, S a b = if a = b ∘ σ then 1 else 0 :=
      fun a b => matrix_swapGates_apply h0 ht a b
    have hSH : ∀ b : Fin N → Bool, Sᴴ b y = if y = b ∘ σ then 1 else 0 := fun b => by
      rw [conjTranspose_apply, hS y b]; split_ifs <;> simp
    simp_rw [hSH, hinv]
    rw [Finset.sum_eq_single (y ∘ σ)]
    · simp only [↓reduceIte, mul_one, Matrix.mul_apply]
      simp_rw [hS, hinv]
      rw [Finset.sum_eq_single (y ∘ σ)]
      · simp
      · intro x _ hne; simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro x _ hne; simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hdiag : ∀ y : Fin N → Bool, (U' * ρ * U'ᴴ) y y = (U * ρ * Uᴴ) (y ∘ σ) (y ∘ σ) := by
    intro y; rw [hmat]; exact hconj (U * ρ * Uᴴ) y
  simp_rw [hdiag]
  let e : (Fin N → Bool) ≃ (Fin N → Bool) := Equiv.arrowCongr σ (Equiv.refl Bool)
  refine Finset.sum_nbij' (fun y => y ∘ σ) (fun y => y ∘ σ)
    (fun y hy => ?_) (fun y hy => ?_)
    (fun y _ => by funext i; simp [σ]) (fun y _ => by funext i; simp [σ]) (fun _ _ => rfl)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    simpa [σ] using hy
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    simpa [σ] using hy

theorem ofCodes_matrix_finCongr {m₁ m₂ : ℕ} (h : m₁ = m₂) (gs : List GateCode)
    (y x : Fin m₁ → Bool) :
    (Circuit.matrix (Circuit.ofCodes m₂ gs)).1 (y ∘ finCongr h.symm) (x ∘ finCongr h.symm) =
      (Circuit.matrix (Circuit.ofCodes m₁ gs)).1 y x := by
  subst h; rfl

end Helpers

section ResourceTheoryAndPseudoresources

/-! ### Section 4: Quantum resource theories, pseudoresources, and Theorem `th:PREFI` -/

/-- **Quantum resource theory** (`main.tex:540–556`): a family of convex, closed sets of free
density matrices `freeStates λ ⊆ S(H_λ)` containing at least one full-rank state at every security
parameter `λ`. -/
structure QuantumResourceTheory (n : ℕ → ℕ) where
  /-- Set of free density matrices `F_λ` on `n(λ)` qubits at security parameter `λ`. -/
  freeStates : ∀ lam : ℕ, Set (Matrix (Fin (n lam) → Bool) (Fin (n lam) → Bool) ℂ)
  isDensity : ∀ lam, ∀ σ ∈ freeStates lam, IsDensityMatrix σ
  isClosed : ∀ lam, IsClosed (freeStates lam)
  convex : ∀ lam, Convex ℝ (freeStates lam)
  hasFullRank : ∀ lam, ∃ σ₀ ∈ freeStates lam, σ₀.PosDef

/-- A map `Λ` is a **free operation** (`main.tex:543`) for resource theory `R` if it maps every
free state to a free state. -/
@[expose] def QuantumResourceTheory.IsFreeOperation {n : ℕ → ℕ} (R : QuantumResourceTheory n)
    (lam₁ lam₂ : ℕ)
    (Λ : Matrix (Fin (n lam₁) → Bool) (Fin (n lam₁) → Bool) ℂ →
      Matrix (Fin (n lam₂) → Bool) (Fin (n lam₂) → Bool) ℂ) : Prop :=
  ∀ σ ∈ R.freeStates lam₁, Λ σ ∈ R.freeStates lam₂

/-- **`η`-gap pseudoresource** (Definition `def:PR`, `main.tex:574–591`): a pair of keyed QPT
generated state ensembles `({ψ_{k(λ)}}, {ϕ_{k'(λ)}})` on `n(λ)` qubits that exhibit an `η(λ)` gap
in relative entropy of resource `R_rel` across all key pairs `(k, k')`, yet are computationally
indistinguishable against polynomial-copy non-uniform QPT distinguishers. -/
structure Pseudoresource where
  /-- Key length `κ(λ)` indexing both state ensembles. -/
  κ : ℕ → ℕ
  /-- Uniform QPT generator for the first keyed ensemble `{ψ_{k(λ)}}`. -/
  gen0 : KeyedQPTStateGenerator κ
  /-- Uniform QPT generator for the second keyed ensemble `{ϕ_{k'(λ)}}`. -/
  gen1 : KeyedQPTStateGenerator κ
  hout : gen0.outQubits = gen1.outQubits
  /-- Underlying quantum resource theory on `gen0.outQubits λ` qubits. -/
  R : QuantumResourceTheory gen0.outQubits
  /-- Resource gap `η(λ)` separating `R_rel(ψ^k)` and `R_rel(ϕ^{k'})`. -/
  η : ℕ → ℝ
  resource_gap :
    ∀ᶠ lam in Filter.atTop, ∀ k k' : Fin (κ lam) → Bool,
      η lam ≤
        |relativeEntropyOfResource (R.freeStates lam) (gen0.outputState lam k) -
          relativeEntropyOfResource (R.freeStates lam)
            (Matrix.reindex
              (Equiv.arrowCongr (finCongr (congrFun hout lam).symm) (Equiv.refl Bool))
              (Equiv.arrowCongr (finCongr (congrFun hout lam).symm) (Equiv.refl Bool))
              (gen1.outputState lam k'))|
  comp_ind :
    EnsembleCompIndistinguishable κ gen0.outQubits gen0.outputState
      (fun lam k' =>
        Matrix.reindex (Equiv.arrowCongr (finCongr (congrFun hout lam).symm) (Equiv.refl Bool))
          (Equiv.arrowCongr (finCongr (congrFun hout lam).symm) (Equiv.refl Bool))
          (gen1.outputState lam k'))

/-- **Theorem `th:PREFI` (`main.tex:601–617`)**: Assuming the existence of an `η`-gap pseudoresource
`P` with `η(λ) ≥ 2 + 1 / poly(λ)` and `κ(λ) = resourceVariation (P.R.freeStates λ) ≤ poly(λ)`,
an EPFI pair exists (directly realized by the two pseudoresource ensembles). -/
def pseudoresource_implies_epfi (P : Pseudoresource)
    (hη : ∃ q : Polynomial ℕ, (∀ lam, 0 < q.eval lam) ∧
      ∀ᶠ lam in Filter.atTop, 2 + ((q.eval lam : ℕ) : ℝ)⁻¹ ≤ P.η lam)
    (hκ : ∃ p : Polynomial ℕ, (∀ lam, 0 < p.eval lam) ∧
      ∀ᶠ lam in Filter.atTop, resourceVariation (P.R.freeStates lam) ≤ ((p.eval lam : ℕ) : ℝ)) :
    EPFIPair where
  κ := P.κ
  gen0 := P.gen0
  gen1 := P.gen1
  hout := P.hout
  pairwise_far := by
    obtain ⟨q, hq_pos, hq_ev⟩ := hη
    obtain ⟨p, hp_pos, hp_ev⟩ := hκ
    refine ⟨p * q, fun lam => by
        rw [Polynomial.eval_mul]; exact Nat.mul_pos (hp_pos lam) (hq_pos lam), ?_⟩
    filter_upwards [P.resource_gap, hq_ev, hp_ev] with lam hgap hη_lam hκ_lam k k'
    let ρ := P.gen0.outputState lam k
    let σ := Matrix.reindex
      (Equiv.arrowCongr (finCongr (congrFun P.hout lam).symm) (Equiv.refl Bool))
      (Equiv.arrowCongr (finCongr (congrFun P.hout lam).symm) (Equiv.refl Bool))
      (P.gen1.outputState lam k')
    have hρ : IsDensityMatrix ρ := P.gen0.isDensityMatrix_outputState lam k
    have hσ : IsDensityMatrix σ :=
      isDensityMatrix_reindex _ (P.gen1.isDensityMatrix_outputState lam k')
    have hwin := winter_relativeEntropyOfResource_continuity_of_density
      (P.R.isDensity lam) (P.R.convex lam) (P.R.hasFullRank lam) hρ hσ
    have hgap_k := hgap k k'
    have hΔ_nn : 0 ≤ traceDistance ρ σ := traceDistance_nonneg ρ σ
    have hp_pos_r : (0 : ℝ) < ((p.eval lam : ℕ) : ℝ) := Nat.cast_pos.mpr (hp_pos lam)
    have hq_pos_r : (0 : ℝ) < ((q.eval lam : ℕ) : ℝ) := Nat.cast_pos.mpr (hq_pos lam)
    have hstep : ((q.eval lam : ℕ) : ℝ)⁻¹ ≤
        traceDistance ρ σ * ((p.eval lam : ℕ) : ℝ) := by
      have hmul : traceDistance ρ σ * resourceVariation (P.R.freeStates lam) ≤
          traceDistance ρ σ * ((p.eval lam : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hκ_lam hΔ_nn
      linarith
    have hpq : (((p * q).eval lam : ℕ) : ℝ)⁻¹ =
        ((p.eval lam : ℕ) : ℝ)⁻¹ * ((q.eval lam : ℕ) : ℝ)⁻¹ := by
      rw [Polynomial.eval_mul, Nat.cast_mul, mul_inv]
    rw [hpq]
    have hdiv := mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr hp_pos_r.le)
    have hrhs : ((p.eval lam : ℕ) : ℝ)⁻¹ * (traceDistance ρ σ * ((p.eval lam : ℕ) : ℝ)) =
        traceDistance ρ σ := by
      field_simp [hp_pos_r.ne']
    linarith
  comp_ind := P.comp_ind

/-- **Theorem `th:PREFI` (polylog-dimension phrasing, `main.tex:602`)**: when the resource gap and
resource variation are parameterized by polynomials in `n(λ) = log₂(d_λ) = P.gen0.outQubits λ`,
polynomial computability of `n(λ)` yields `EPFIPair` directly. -/
def pseudoresource_implies_epfi_of_polylog_dim (P : Pseudoresource)
    (hη : ∃ q : Polynomial ℕ, (∀ m, 0 < q.eval m) ∧
      ∀ᶠ lam in Filter.atTop, 2 + ((q.eval (P.gen0.outQubits lam) : ℕ) : ℝ)⁻¹ ≤ P.η lam)
    (hκ : ∃ p : Polynomial ℕ, (∀ m, 0 < p.eval m) ∧
      ∀ᶠ lam in Filter.atTop,
        resourceVariation (P.R.freeStates lam) ≤ ((p.eval (P.gen0.outQubits lam) : ℕ) : ℝ)) :
    EPFIPair :=
  pseudoresource_implies_epfi P
    (by
      obtain ⟨r, _, hr_le⟩ :=
        exists_pos_polynomial_bound_of_computable_unary P.gen0.computable_out
      obtain ⟨q, hq_pos, hq_ev⟩ := hη
      have hpoly_mono : ∀ {a b : ℕ}, a ≤ b → q.eval a ≤ q.eval b := fun hab => by
        rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
        exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab i)
      refine ⟨q.comp r, fun lam => by rw [Polynomial.eval_comp]; exact hq_pos _, ?_⟩
      filter_upwards [hq_ev] with lam hlam
      rw [Polynomial.eval_comp]
      have hq_le : q.eval (P.gen0.outQubits lam) ≤ q.eval (r.eval lam) := hpoly_mono (hr_le lam)
      have hinv : ((q.eval (r.eval lam) : ℕ) : ℝ)⁻¹ ≤
          ((q.eval (P.gen0.outQubits lam) : ℕ) : ℝ)⁻¹ :=
        inv_anti₀ (Nat.cast_pos.mpr (hq_pos _)) (Nat.cast_le.mpr hq_le)
      linarith)
    (by
      obtain ⟨r, _, hr_le⟩ :=
        exists_pos_polynomial_bound_of_computable_unary P.gen0.computable_out
      obtain ⟨p, hp_pos, hp_ev⟩ := hκ
      have hpoly_mono : ∀ {a b : ℕ}, a ≤ b → p.eval a ≤ p.eval b := fun hab => by
        rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
        exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab i)
      refine ⟨p.comp r, fun lam => by rw [Polynomial.eval_comp]; exact hp_pos _, ?_⟩
      filter_upwards [hp_ev] with lam hlam
      rw [Polynomial.eval_comp]
      exact hlam.trans (Nat.cast_le.mpr (hpoly_mono (hr_le lam))))

/-- Combining Theorem `th:PREFI` and Theorem 3.3 (`main.tex:624`): every `η`-gap pseudoresource
with `η ≥ 2 + 1/poly` and `κ = polylog(d)` yields a keyed canonical quantum commitment scheme. -/
theorem pseudoresource_implies_quantum_commitment (P : Pseudoresource)
    (hη : ∃ q : Polynomial ℕ, (∀ lam, 0 < q.eval lam) ∧
      ∀ᶠ lam in Filter.atTop, 2 + ((q.eval lam : ℕ) : ℝ)⁻¹ ≤ P.η lam)
    (hκ : ∃ p : Polynomial ℕ, (∀ lam, 0 < p.eval lam) ∧
      ∀ᶠ lam in Filter.atTop, resourceVariation (P.R.freeStates lam) ≤ ((p.eval lam : ℕ) : ℝ)) :
    ∃ C : KeyedCanonicalQuantumCommitment P.κ,
      C.KeyedHonestStatisticalBinding ∧ C.KeyedComputationalHiding :=
  epfi_implies_quantum_commitment (pseudoresource_implies_epfi P hη hκ)

/-- **Remark 4.4** (`main.tex:620–622`): the construction of EPFI pairs extends beyond the relative
entropy of resource to any asymptotically continuous state functional / resource monotone `M` with
continuity scale `f(λ) ≤ poly(λ)` and additive term `g(λ)` whenever the gap satisfies
`|M(ψ^k) - M(ϕ^{k'})| ≥ g(λ) + 1/poly(λ)` uniformly over all key pairs. -/
def asymptotically_continuous_monotone_implies_epfi
    (κ : ℕ → ℕ) (gen0 gen1 : KeyedQPTStateGenerator κ) (hout : gen0.outQubits = gen1.outQubits)
    (M : ∀ lam, Matrix (Fin (gen0.outQubits lam) → Bool) (Fin (gen0.outQubits lam) → Bool) ℂ → ℝ)
    (f g η : ℕ → ℝ)
    (hcont : ∀ lam (ρ σ : Matrix (Fin (gen0.outQubits lam) → Bool)
        (Fin (gen0.outQubits lam) → Bool) ℂ),
      IsDensityMatrix ρ → IsDensityMatrix σ →
      |M lam ρ - M lam σ| ≤ traceDistance ρ σ * f lam + g lam)
    (hgap : ∀ᶠ lam in Filter.atTop, ∀ (k k' : Fin (κ lam) → Bool),
      η lam ≤ |M lam (gen0.outputState lam k) -
        M lam (Matrix.reindex
          (Equiv.arrowCongr (finCongr (congrFun hout lam).symm) (Equiv.refl Bool))
          (Equiv.arrowCongr (finCongr (congrFun hout lam).symm) (Equiv.refl Bool))
          (gen1.outputState lam k'))|)
    (hη : ∃ q : Polynomial ℕ, (∀ lam, 0 < q.eval lam) ∧
      ∀ᶠ lam in Filter.atTop, g lam + ((q.eval lam : ℕ) : ℝ)⁻¹ ≤ η lam)
    (hf : ∃ p : Polynomial ℕ, (∀ lam, 0 < p.eval lam) ∧
      ∀ᶠ lam in Filter.atTop, f lam ≤ ((p.eval lam : ℕ) : ℝ))
    (hcomp : EnsembleCompIndistinguishable κ gen0.outQubits
      (fun lam k => gen0.outputState lam k)
      (fun lam k' => Matrix.reindex
        (Equiv.arrowCongr (finCongr (congrFun hout lam).symm) (Equiv.refl Bool))
        (Equiv.arrowCongr (finCongr (congrFun hout lam).symm) (Equiv.refl Bool))
        (gen1.outputState lam k'))) :
    EPFIPair where
  κ := κ
  gen0 := gen0
  gen1 := gen1
  hout := hout
  pairwise_far := by
    obtain ⟨q, hq_pos, hq_ev⟩ := hη
    obtain ⟨p, hp_pos, hp_ev⟩ := hf
    refine ⟨p * q, fun lam => by
        rw [Polynomial.eval_mul]; exact Nat.mul_pos (hp_pos lam) (hq_pos lam), ?_⟩
    filter_upwards [hgap, hq_ev, hp_ev] with lam hgap_lam hη_lam hf_lam k k'
    let ρ := gen0.outputState lam k
    let σ := Matrix.reindex
      (Equiv.arrowCongr (finCongr (congrFun hout lam).symm) (Equiv.refl Bool))
      (Equiv.arrowCongr (finCongr (congrFun hout lam).symm) (Equiv.refl Bool))
      (gen1.outputState lam k')
    have hρ : IsDensityMatrix ρ := gen0.isDensityMatrix_outputState lam k
    have hσ : IsDensityMatrix σ :=
      isDensityMatrix_reindex _ (gen1.isDensityMatrix_outputState lam k')
    have hM := hcont lam ρ σ hρ hσ
    have hΔ_nn : 0 ≤ traceDistance ρ σ := traceDistance_nonneg ρ σ
    have hp_pos_r : (0 : ℝ) < ((p.eval lam : ℕ) : ℝ) := Nat.cast_pos.mpr (hp_pos lam)
    have hstep : ((q.eval lam : ℕ) : ℝ)⁻¹ ≤ traceDistance ρ σ * ((p.eval lam : ℕ) : ℝ) := by
      have hmul : traceDistance ρ σ * f lam ≤ traceDistance ρ σ * ((p.eval lam : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hf_lam hΔ_nn
      linarith [hgap_lam k k']
    have hpq : (((p * q).eval lam : ℕ) : ℝ)⁻¹ =
        ((p.eval lam : ℕ) : ℝ)⁻¹ * ((q.eval lam : ℕ) : ℝ)⁻¹ := by
      rw [Polynomial.eval_mul, Nat.cast_mul, mul_inv]
    rw [hpq]
    have hdiv := mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr hp_pos_r.le)
    have hrhs : ((p.eval lam : ℕ) : ℝ)⁻¹ * (traceDistance ρ σ * ((p.eval lam : ℕ) : ℝ)) =
        traceDistance ρ σ := by
      field_simp [hp_pos_r.ne']
    linarith
  comp_ind := hcomp

end ResourceTheoryAndPseudoresources

end Papers.arxiv_2504_15025
