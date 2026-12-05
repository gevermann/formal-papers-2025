module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Labriet, Lucia Morey, Luc Vinet,
   "Algebraic interpretation of discrete families of matrix valued orthogonal polynomials",
   arXiv:2510.25948 (v2), https://arxiv.org/abs/2510.25948. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25948.KrawtchoukMatrix

/-!
# Second $2 \times 2$ Krawtchouk Matrix-Valued Orthogonal Polynomials

Formalization of Section 4.2 (*Another $2 \times 2$ Krawtchouk type*, `MVOP_algebrav4.tex`,
`lines 795–858`) of Labriet–Morey–Vinet, *Algebraic interpretation of discrete families of matrix
valued orthogonal polynomials* (`arXiv:2510.25948v2`).

- **Main declarations**: `krawtchoukSecondF`, `krawtchoukSecondPhi`, `krawtchoukSecondP_action`,
  `krawtchoukSecondH_action`, `krawtchoukSecond_action_paper_counterexamples`,
  `krawtchoukSecondL`, `krawtchoukSecondD`, `krawtchoukSecondR`, `krawtchoukSecondWeightMat`,
  `krawtchoukSecondTheta`, `krawtchoukSecond_alternant_factorization`, `krawtchoukSecondL_inv_eq`,
  `krawtchoukSecondDetPoly_eval`, `krawtchoukSecondDetPoly_natDegree`,
  `krawtchoukSecondL_singular_witness`, `krawtchoukSecondL_nonsingular_pi_div_two`,
  `krawtchoukSecond_parseval_orthogonality`, `krawtchoukSecond_orthogonality`.
- **Source correspondence**: `lines 795–858`, `\label{eq:L-2nd-Krawt}` (`line 828`), inverse
  (`line 836`), and orthogonality (`line 854`).
- **Source discrepancies**:
  1. `lines 808–814`: the printed `A_k = diag(ρ^-_k, ρ^-_{k+N+1})` and
     `B_k = diag(λ_k, λ_{k+N+1})` describe the first-power operators `P, H` (not `P^2, H^2`),
     omit the factors `sin a` on `A_k` and `cos a` on `B_k`, and omit the boundary coupling
     `E_0 = [[0, 0], [sin(a) ρ^-_{N+1}, 0]]` between `f_0` and `f_N` (captured in
     `krawtchoukSecondP_action` and refuted in `krawtchoukSecond_action_paper_counterexamples`).
-/

@[expose] public section

namespace Papers.arxiv_2510_25948

open Matrix Polynomial
open scoped ComplexConjugate InnerProductSpace Matrix.Module

/-! ### 1. Split Basis `(f_k)`, Eigenbasis `(Φ'_j)`, and Exact Operator Actions (`lines 797–814`) -/

section SecondBasisAndAction

/-- Split index equivalence `(Fin (N + 1) × Fin 2) ≃ Fin ((2 * N + 1) + 1)` sending
`(k, i)` to `k + i * (N + 1)`. -/
def krawtchoukSecondIndexEquiv (N : ℕ) : Fin (N + 1) × Fin 2 ≃ Fin (2 * N + 1 + 1) :=
  (Equiv.prodComm (Fin (N + 1)) (Fin 2)).trans
    (finProdFinEquiv.trans (finCongr (by omega)))

@[simp]
theorem krawtchoukSecondIndexEquiv_val (N : ℕ) (k : Fin (N + 1)) (i : Fin 2) :
    (krawtchoukSecondIndexEquiv N (k, i)).1 = k.1 + i.1 * (N + 1) := by
  simp [krawtchoukSecondIndexEquiv, finProdFinEquiv, mul_comm]

/-- Split $M_2(\mathbb{C})$-basis `f_k = (|k⟩, |k + N + 1⟩)` (`line 799`). -/
noncomputable def krawtchoukSecondF (N : ℕ) :
    Module.Basis (Fin (N + 1)) (Matrix (Fin 2) (Fin 2) ℂ) (Fin 2 → KrawtchoukSpace (2 * N + 1)) :=
  complexBasisToModuleBasis
    ((krawtchoukKet (2 * N + 1)).toBasis.reindex (krawtchoukSecondIndexEquiv N).symm)

/-- Split $M_2(\mathbb{C})$-eigenbasis `Φ'_j = (|φ_j⟩, |φ_{j + N + 1}⟩)` (`line 799`). -/
noncomputable def krawtchoukSecondPhi (N : ℕ) (a : ℝ) (ha0 : 0 < a) (haπ : a < Real.pi) :
    Module.Basis (Fin (N + 1)) (Matrix (Fin 2) (Fin 2) ℂ) (Fin 2 → KrawtchoukSpace (2 * N + 1)) :=
  complexBasisToModuleBasis
    ((krawtchoukPhiBasis (2 * N + 1) a ha0 haπ).reindex (krawtchoukSecondIndexEquiv N).symm)

@[simp] theorem krawtchoukSecondF_apply (N : ℕ) (k : Fin (N + 1)) (i : Fin 2) :
    krawtchoukSecondF N k i = krawtchoukKet (2 * N + 1) (krawtchoukSecondIndexEquiv N (k, i)) := by
  simp [krawtchoukSecondF]

@[simp] theorem krawtchoukSecondPhi_apply (N : ℕ) (a : ℝ) (ha0 : 0 < a) (haπ : a < Real.pi)
    (j : Fin (N + 1)) (ℓ : Fin 2) :
    krawtchoukSecondPhi N a ha0 haπ j ℓ =
      krawtchoukPhi (2 * N + 1) a (krawtchoukSecondIndexEquiv N (j, ℓ)) := by
  simp [krawtchoukSecondPhi]

/-- Orthonormality of `krawtchoukSecondF N`. -/
theorem krawtchoukSecondF_orthonormal (N : ℕ) :
    IsMatOrthonormal (n := 2) (krawtchoukSecondF N) := by
  rw [krawtchoukSecondF, isMatOrthonormal_complexBasisToModuleBasis_iff, orthonormal_iff_ite]
  intro p q
  simp only [Module.Basis.coe_reindex, OrthonormalBasis.coe_toBasis, Function.comp_apply,
    Equiv.symm_symm, krawtchoukKet_inner_ket, (krawtchoukSecondIndexEquiv N).injective.eq_iff]

/-- Orthonormality of `krawtchoukSecondPhi N a ha0 haπ`. -/
theorem krawtchoukSecondPhi_orthonormal (N : ℕ) (a : ℝ) (ha0 : 0 < a) (haπ : a < Real.pi) :
    IsMatOrthonormal (n := 2) (krawtchoukSecondPhi N a ha0 haπ) := by
  rw [krawtchoukSecondPhi, isMatOrthonormal_complexBasisToModuleBasis_iff, orthonormal_iff_ite]
  intro p q
  simp only [Module.Basis.coe_reindex, Function.comp_apply, Equiv.symm_symm,
    krawtchoukPhiBasis_apply]
  simpa [(krawtchoukSecondIndexEquiv N).injective.eq_iff] using
    orthonormal_iff_ite.mp (krawtchoukPhi_orthonormal (2 * N + 1) a ha0 haπ)
      (krawtchoukSecondIndexEquiv N p) (krawtchoukSecondIndexEquiv N q)

/-- Diagonal eigenvalue matrix `Λ₂(k) = diag(λ_k, λ_{k+N+1})` of `H` on `f_k`. -/
noncomputable def krawtchoukSecondLambdaMat (N : ℕ) (k : Fin (N + 1)) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![(krawtchoukLambda (2 * N + 1) k.1 : ℂ),
    (krawtchoukLambda (2 * N + 1) (k.1 + N + 1) : ℂ)]

/-- Eigenvalue matrix `α₂(j) = diag(2N+1 - 2j, 2N+1 - 2(j+N+1))` of `P` on `Φ'_j`. -/
noncomputable def krawtchoukSecondAlpha (N : ℕ) (j : Fin (N + 1)) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![((2 * N + 1 : ℂ) - 2 * (j.1 : ℂ)),
    ((2 * N + 1 : ℂ) - 2 * ((j.1 + N + 1 : ℕ) : ℂ))]

/-- Repaired sub-diagonal block `A₂'(k) = diag(if 0 < k then sin a * ρ^-_k else 0,
if 0 < k then sin a * ρ^-_{k+N+1} else 0)`. -/
noncomputable def krawtchoukSecondA (N : ℕ) (a : ℝ) (k : Fin (N + 1)) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![if 0 < k.1 then (Real.sin a * krawtchoukRhoMinus (2 * N + 1) k.1 : ℂ) else 0,
    if 0 < k.1 then (Real.sin a * krawtchoukRhoMinus (2 * N + 1) (k.1 + N + 1) : ℂ) else 0]

/-- Repaired diagonal block `B₂'(k) = diag(cos a * λ_k, cos a * λ_{k+N+1})`. -/
noncomputable def krawtchoukSecondB (N : ℕ) (a : ℝ) (k : Fin (N + 1)) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![(Real.cos a * krawtchoukLambda (2 * N + 1) k.1 : ℂ),
    (Real.cos a * krawtchoukLambda (2 * N + 1) (k.1 + N + 1) : ℂ)]

/-- Corner coupling matrix `E_0 = [[0, 0], [sin(a) ρ^-_{N+1}, 0]]` linking `f_0` and `f_N`. -/
noncomputable def krawtchoukSecondCorner (N : ℕ) (a : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![0, 0], ![(Real.sin a * krawtchoukRhoMinus (2 * N + 1) (N + 1) : ℂ), 0]]

/-- Printed matrix `A_k` from `lines 810–814` (omitting `sin a`). -/
noncomputable def krawtchoukSecondPaperA (N : ℕ) (k : Fin (N + 1)) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![(krawtchoukRhoMinus (2 * N + 1) k.1 : ℂ),
    (krawtchoukRhoMinus (2 * N + 1) (k.1 + N + 1) : ℂ)]

/-- Printed matrix `B_k` from `lines 810–814` (omitting `cos a`). -/
noncomputable def krawtchoukSecondPaperB (N : ℕ) (k : Fin (N + 1)) : Matrix (Fin 2) (Fin 2) ℂ :=
  krawtchoukSecondLambdaMat N k

/-- Equational definition of `krawtchoukSecondLambdaMat`. -/
theorem krawtchoukSecondLambdaMat_def (N : ℕ) (k : Fin (N + 1)) :
    krawtchoukSecondLambdaMat N k = Matrix.diagonal ![(krawtchoukLambda (2 * N + 1) k.1 : ℂ),
      (krawtchoukLambda (2 * N + 1) (k.1 + N + 1) : ℂ)] := rfl

/-- Equational definition of `krawtchoukSecondAlpha`. -/
theorem krawtchoukSecondAlpha_def (N : ℕ) (j : Fin (N + 1)) :
    krawtchoukSecondAlpha N j = Matrix.diagonal ![((2 * N + 1 : ℂ) - 2 * (j.1 : ℂ)),
      ((2 * N + 1 : ℂ) - 2 * ((j.1 + N + 1 : ℕ) : ℂ))] := rfl

/-- Equational definition of `krawtchoukSecondA`. -/
theorem krawtchoukSecondA_def (N : ℕ) (a : ℝ) (k : Fin (N + 1)) :
    krawtchoukSecondA N a k = Matrix.diagonal
      ![if 0 < k.1 then (Real.sin a * krawtchoukRhoMinus (2 * N + 1) k.1 : ℂ) else 0,
        if 0 < k.1 then (Real.sin a * krawtchoukRhoMinus (2 * N + 1) (k.1 + N + 1) : ℂ) else 0] :=
  rfl

/-- Equational definition of `krawtchoukSecondB`. -/
theorem krawtchoukSecondB_def (N : ℕ) (a : ℝ) (k : Fin (N + 1)) :
    krawtchoukSecondB N a k = Matrix.diagonal ![(Real.cos a * krawtchoukLambda (2 * N + 1) k.1 : ℂ),
      (Real.cos a * krawtchoukLambda (2 * N + 1) (k.1 + N + 1) : ℂ)] := rfl

/-- Equational definition of `krawtchoukSecondCorner`. -/
theorem krawtchoukSecondCorner_def (N : ℕ) (a : ℝ) :
    krawtchoukSecondCorner N a =
      Matrix.of ![![0, 0], ![(Real.sin a * krawtchoukRhoMinus (2 * N + 1) (N + 1) : ℂ), 0]] := rfl

/-- Equational definition of `krawtchoukSecondPaperA`. -/
theorem krawtchoukSecondPaperA_def (N : ℕ) (k : Fin (N + 1)) :
    krawtchoukSecondPaperA N k = Matrix.diagonal ![(krawtchoukRhoMinus (2 * N + 1) k.1 : ℂ),
      (krawtchoukRhoMinus (2 * N + 1) (k.1 + N + 1) : ℂ)] := rfl

/-- Equational definition of `krawtchoukSecondPaperB`. -/
theorem krawtchoukSecondPaperB_def (N : ℕ) (k : Fin (N + 1)) :
    krawtchoukSecondPaperB N k = krawtchoukSecondLambdaMat N k := rfl

private lemma krawtchoukSecondA_conjTranspose (N : ℕ) (a : ℝ) (k : Fin (N + 1)) :
    (krawtchoukSecondA N a k)ᴴ = krawtchoukSecondA N a k := by
  ext r c; by_cases hrc : r = c
  · subst hrc
    simp only [krawtchoukSecondA, conjTranspose_apply, Matrix.diagonal_apply, ↓reduceIte,
      RCLike.star_def]
    fin_cases r <;> dsimp <;> split_ifs <;>
      first | (rw [← Complex.ofReal_mul]; exact Complex.conj_ofReal _) | exact map_zero _
  · simp [krawtchoukSecondA, hrc, Ne.symm hrc]

private lemma krawtchoukSecondCorner_conjTranspose (N : ℕ) (a : ℝ) :
    (krawtchoukSecondCorner N a)ᴴ = Matrix.of
      ![![0, (Real.sin a * krawtchoukRhoMinus (2 * N + 1) (N + 1) : ℂ)], ![0, 0]] := by
  ext r c; fin_cases r <;> fin_cases c <;>
    simp only [krawtchoukSecondCorner, conjTranspose_apply, Matrix.of_apply, RCLike.star_def] <;>
    first | exact map_zero _ | (rw [← Complex.ofReal_mul]; exact Complex.conj_ofReal _)

private lemma second_trid_action (N : ℕ) (a : ℝ)
    (T : KrawtchoukSpace (2 * N + 1) →ₗ[ℂ] KrawtchoukSpace (2 * N + 1))
    (v : Fin (2 * N + 1 + 1) → KrawtchoukSpace (2 * N + 1)) (c : ℂ)
    (hT : ∀ s : Fin (2 * N + 1 + 1), T (v s) =
      c • ((if hs1 : s.1 + 1 ≤ 2 * N + 1 then
          (Real.sin a * krawtchoukRhoPlus (2 * N + 1) s.1 : ℂ) • v ⟨s.1 + 1, by omega⟩ else 0) +
        (Real.cos a * krawtchoukLambda (2 * N + 1) s.1 : ℂ) • v s +
        (if hs0 : 0 < s.1 then
          (Real.sin a * krawtchoukRhoMinus (2 * N + 1) s.1 : ℂ) • v ⟨s.1 - 1, by omega⟩
        else 0)))
    (u : Fin (N + 1) → Fin 2 → KrawtchoukSpace (2 * N + 1))
    (hu : ∀ r i, u r i = v (krawtchoukSecondIndexEquiv N (r, i))) (k : Fin (N + 1)) :
    let A := krawtchoukSecondA N a
    let B := krawtchoukSecondB N a
    let E0 := krawtchoukSecondCorner N a
    T.mapMatrixModule (Fin 2) (u k) =
      c • ((if hk : k.1 + 1 ≤ N then (A ⟨k.1 + 1, by omega⟩)ᴴ • u ⟨k.1 + 1, by omega⟩
          else E0ᴴ • u ⟨0, Nat.succ_pos N⟩) +
        B k • u k +
        (if hk0 : 0 < k.1 then A k • u ⟨k.1 - 1, by omega⟩ else E0 • u ⟨N, by omega⟩)) := by
  intro A B E0
  have hv (r : Fin (N + 1)) (i : Fin 2) {s : ℕ} (hs : s = r.1 + i.1 * (N + 1)) :
      v ⟨s, by have := r.2; have := i.2; nlinarith⟩ = u r i := by
    rw [hu r i]; congr 1; ext; simp [hs]
  have hklt := Nat.lt_succ_iff.mp k.2
  funext i
  simp only [LinearMap.mapMatrixModule_apply, LinearMap.compLeft_apply, Function.comp_apply]
  rw [hu k i, hT, krawtchoukRhoPlus_eq_rhoMinus_succ, ← hu k i]
  simp only [Pi.smul_apply, Pi.add_apply]
  refine congrArg (fun x : KrawtchoukSpace (2 * N + 1) ↦ c • x) ?_
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · have hidx : (krawtchoukSecondIndexEquiv N (k, 0)).1 = k.1 := by simp
    simp only [hidx, show k.1 + 1 ≤ 2 * N + 1 by omega, ↓reduceDIte, Matrix.Module.smul_apply,
      Fin.sum_univ_two]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · split_ifs with hk1
      · rw [hv ⟨k.1 + 1, by omega⟩ 0 (by simp), krawtchoukSecondA_conjTranspose]
        simp [krawtchoukSecondA]
      · have hkN : k.1 = N := by omega
        rw [hv ⟨0, Nat.succ_pos N⟩ 1 (by simp [hkN]), krawtchoukSecondCorner_conjTranspose]
        simp [hkN]
    · simp [B, krawtchoukSecondB]
    · split_ifs with hk0
      · rw [hv ⟨k.1 - 1, by omega⟩ 0 (by simp)]
        simp [A, krawtchoukSecondA, hk0]
      · simp [E0, krawtchoukSecondCorner]
  · have hidx : (krawtchoukSecondIndexEquiv N (k, 1)).1 = k.1 + N + 1 := by simp; omega
    have hk0' : 0 < k.1 + N + 1 := by omega
    simp only [hidx, hk0', ↓reduceDIte, Matrix.Module.smul_apply, Fin.sum_univ_two]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · split_ifs with hs1 hk1 <;> try (exfalso; omega)
      · rw [hv ⟨k.1 + 1, by omega⟩ 1 (by simp; omega), krawtchoukSecondA_conjTranspose]
        simp [krawtchoukSecondA, show k.1 + N + 1 + 1 = k.1 + 1 + N + 1 by omega]
      · simp [E0, krawtchoukSecondCorner_conjTranspose]
    · simp [B, krawtchoukSecondB, add_assoc]
    · split_ifs with hk0
      · rw [hv ⟨k.1 - 1, by omega⟩ 1 (by simp; omega)]
        simp [A, krawtchoukSecondA, hk0]
      · have hkzero : k.1 = 0 := by omega
        rw [hv ⟨N, by omega⟩ 0 (by simp [hkzero])]
        simp [E0, krawtchoukSecondCorner, hkzero]

/-- Exact action of `P` on `(Φ'_j)` and `(f_k)` (`lines 808–814`):
`P` is self-adjoint, acts diagonally on `(Φ'_j)` with `α₂(j) = diag(2N+1 - 2j, 2N+1 - 2(j+N+1))`,
acts tridiagonally with `(krawtchoukSecondA, krawtchoukSecondB)` on strictly interior `0 < k < N`,
and couples `f_0` to `f_N` via `krawtchoukSecondCorner` (`E_0`). -/
theorem krawtchoukSecondP_action (N : ℕ) (a : ℝ) (ha0 : 0 < a) (haπ : a < Real.pi) :
    let m := 2 * N + 1
    let Pm := (krawtchoukP m a).mapMatrixModule (Fin 2)
    let f := krawtchoukSecondF N
    let Φ' := krawtchoukSecondPhi N a ha0 haπ
    let A := krawtchoukSecondA N a
    let B := krawtchoukSecondB N a
    let E0 := krawtchoukSecondCorner N a
    IsMatSelfAdjoint (n := 2) Pm ∧
    (∀ j : Fin (N + 1), Pm (Φ' j) = krawtchoukSecondAlpha N j • Φ' j) ∧
    (∀ k : Fin (N + 1), Pm (f k) =
      (if hk : k.1 + 1 ≤ N then (A ⟨k.1 + 1, by omega⟩)ᴴ • f ⟨k.1 + 1, by omega⟩
        else E0ᴴ • f ⟨0, Nat.succ_pos N⟩) +
      B k • f k +
      (if hk0 : 0 < k.1 then A k • f ⟨k.1 - 1, by omega⟩ else E0 • f ⟨N, by omega⟩)) ∧
    (∀ (k : Fin (N + 1)), 0 < k.1 → (hkN : k.1 < N) → Pm (f k) =
      (A ⟨k.1 + 1, by omega⟩)ᴴ • f ⟨k.1 + 1, by omega⟩ + B k • f k +
        A k • f ⟨k.1 - 1, by omega⟩) := by
  intro m Pm f Φ' A B E0
  have hSelf := (isMatSelfAdjoint_mapMatrixModule_iff (n := 2) (krawtchoukP m a)).mpr
    (krawtchoukP_isSymmetric m a)
  have hPhi : ∀ j : Fin (N + 1), Pm (Φ' j) = krawtchoukSecondAlpha N j • Φ' j := fun j ↦ by
    funext i
    simp only [Pm, m, LinearMap.mapMatrixModule_apply, LinearMap.compLeft_apply,
      Function.comp_apply, Φ', krawtchoukSecondPhi_apply, krawtchoukP_phi (2 * N + 1) a ha0 haπ,
      krawtchoukSecondIndexEquiv_val, Matrix.Module.smul_apply, krawtchoukSecondAlpha]
    fin_cases i <;> simp [add_assoc]
  have hact (k : Fin (N + 1)) :=
    second_trid_action N a (krawtchoukP (2 * N + 1) a) (krawtchoukKet (2 * N + 1)) 1
      (fun s ↦ by simpa using krawtchoukP_ket (2 * N + 1) a s) f
      (fun r i ↦ krawtchoukSecondF_apply N r i) k
  refine ⟨hSelf, hPhi, fun k ↦ ?_, fun k hk0 hkN ↦ ?_⟩
  · simpa [Pm, m, one_smul] using hact k
  · simpa [Pm, m, one_smul, hk0, show k.1 + 1 ≤ N by omega] using hact k

/-- Exact action of `H` on `(f_k)` and `(Φ'_j)` (`line 808`): `H` is self-adjoint, strictly
diagonal on `(f_k)` with `Λ₂(k) = diag(λ_k, λ_{k+N+1})`, and corner-coupled tridiagonal on
`(Φ'_j)` with negated coefficients `(-A₂'(j), -B₂'(j), -E_0)`. -/
theorem krawtchoukSecondH_action (N : ℕ) (a : ℝ) (ha0 : 0 < a) (haπ : a < Real.pi) :
    let m := 2 * N + 1
    let Hm := (krawtchoukH m).mapMatrixModule (Fin 2)
    let f := krawtchoukSecondF N
    let Φ' := krawtchoukSecondPhi N a ha0 haπ
    let A := krawtchoukSecondA N a
    let B := krawtchoukSecondB N a
    let E0 := krawtchoukSecondCorner N a
    IsMatSelfAdjoint (n := 2) Hm ∧
    (∀ k : Fin (N + 1), Hm (f k) = krawtchoukSecondLambdaMat N k • f k) ∧
    (∀ j : Fin (N + 1), Hm (Φ' j) =
      -(if hj : j.1 + 1 ≤ N then (A ⟨j.1 + 1, by omega⟩)ᴴ • Φ' ⟨j.1 + 1, by omega⟩
        else E0ᴴ • Φ' ⟨0, Nat.succ_pos N⟩) -
      B j • Φ' j -
      (if hj0 : 0 < j.1 then A j • Φ' ⟨j.1 - 1, by omega⟩ else E0 • Φ' ⟨N, by omega⟩)) := by
  intro m Hm f Φ' A B E0
  have hSelf := (isMatSelfAdjoint_mapMatrixModule_iff (n := 2) (krawtchoukH m)).mpr
    (krawtchoukH_isSymmetric m)
  have hf : ∀ k : Fin (N + 1), Hm (f k) = krawtchoukSecondLambdaMat N k • f k := fun k ↦ by
    funext i
    simp only [Hm, m, LinearMap.mapMatrixModule_apply, LinearMap.compLeft_apply,
      Function.comp_apply, f, krawtchoukSecondF_apply, krawtchoukH_ket,
      krawtchoukSecondIndexEquiv_val, Matrix.Module.smul_apply, krawtchoukSecondLambdaMat]
    fin_cases i <;> simp [show k.1 + (N + 1) = k.1 + N + 1 by omega]
  refine ⟨hSelf, hf, fun j ↦ ?_⟩
  have htrid := second_trid_action N a (krawtchoukH m) (krawtchoukPhi m a) (-1)
    (fun s ↦ by rw [krawtchoukH_phi m a ha0 haπ s, neg_one_smul]; abel) Φ'
    (fun r i ↦ krawtchoukSecondPhi_apply N a ha0 haπ r i) j
  simp only [neg_one_smul, neg_add] at htrid
  simpa [Hm, m, sub_eq_add_neg, add_assoc] using htrid

/-- Erratum counterexamples (`lines 808–814`):
1. `P^2` at `N = 1, a = π/2` has `(0, 0)`-block coupling
   `0 ≠ √3 = (krawtchoukSecondPaperA 1 1)ᴴ 0 0`.
2. `H^2` on `f_0` has `(0, 0)`-eigenvalue `9 ≠ -3 = (krawtchoukSecondPaperB 1 0)_{0,0}`.
3. `P` omits `cos a` and `sin a` (`matInner (P f_0) (f_0) ≠ krawtchoukSecondPaperB 1 0` at
   `a = π/2`, and `(matInner (P f_1) (f_0))_{0,0} = √(3/2) ≠ √3` at `a = π/4`).
4. Even with `sin a` and `cos a`, `P f_0` has a nonzero `f_1`-boundary coupling `⟪|1⟩, P |2⟩⟫ = 2`
   at `N = 1, a = π/2` (`krawtchoukSecondCorner`). -/
theorem krawtchoukSecond_action_paper_counterexamples :
    let f := krawtchoukSecondF 1
    let P2 := (krawtchoukP 3 (Real.pi / 2) ^ 2).mapMatrixModule (Fin 2)
    let H2 := (krawtchoukH 3 ^ 2).mapMatrixModule (Fin 2)
    let Ppi2 := (krawtchoukP 3 (Real.pi / 2)).mapMatrixModule (Fin 2)
    let Ppi4 := (krawtchoukP 3 (Real.pi / 4)).mapMatrixModule (Fin 2)
    matInner (n := 2) (P2 (f 0)) (f 1) ≠ (krawtchoukSecondPaperA 1 1)ᴴ ∧
    matInner (n := 2) (H2 (f 0)) (f 0) ≠ krawtchoukSecondPaperB 1 0 ∧
    matInner (n := 2) (Ppi2 (f 0)) (f 0) ≠ krawtchoukSecondPaperB 1 0 ∧
    matInner (n := 2) (Ppi4 (f 1)) (f 0) ≠ krawtchoukSecondPaperA 1 1 ∧
    ⟪f 1 0, Ppi2 (f 0) 1⟫_ℂ ≠ 0 := by
  intro f P2 H2 Ppi2 Ppi4
  have ha0 : (0 : ℝ) < Real.pi / 2 := Real.pi_div_two_pos
  have haπ : Real.pi / 2 < Real.pi := by linarith [Real.pi_pos]
  have ha40 : (0 : ℝ) < Real.pi / 4 := by positivity
  have ha4π : Real.pi / 4 < Real.pi := by linarith [Real.pi_pos]
  have hf_val (k i : Fin 2) {s : ℕ} (hs : s = k.1 + i.1 * 2) :
      f k i = krawtchoukKet 3 ⟨s, by have := k.2; have := i.2; omega⟩ := by
    simp only [f, krawtchoukSecondF_apply]; congr 1; ext; simp [hs]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h00 := congr_fun (congr_fun h 0) 0
    rw [matInner_fun_apply] at h00
    change ⟪f 1 0, (krawtchoukP 3 (Real.pi / 2) ^ 2) (f 0 0)⟫_ℂ = _ at h00
    rw [hf_val 0 0 rfl, hf_val 1 0 rfl, sq, mul_apply_eq_comp, krawtchoukP_ket] at h00
    simp only [Fin.val_zero, zero_add, show 1 ≤ 3 by decide, ↓reduceDIte, lt_self_iff_false,
      add_zero, map_add, LinearMap.map_smul, krawtchoukP_ket] at h00
    simp only [show 1 + 1 ≤ 3 by decide, Nat.zero_lt_succ, ↓reduceDIte,
      inner_add_right, inner_smul_right, krawtchoukKet_inner_ket] at h00
    have h00' : (0 : ℂ) = (Real.sqrt 3 : ℂ) := by
      simpa [krawtchoukSecondPaperA, krawtchoukRhoMinus_def, Real.cos_pi_div_two, Fin.ext_iff]
        using h00
    exact (by positivity : (0 : ℝ) < Real.sqrt 3).ne' (Complex.ofReal_injective h00').symm
  · have h00 := congr_fun (congr_fun h 0) 0
    rw [matInner_fun_apply] at h00
    change ⟪f 0 0, (krawtchoukH 3 ^ 2) (f 0 0)⟫_ℂ = _ at h00
    rw [hf_val 0 0 rfl, sq, mul_apply_eq_comp, krawtchoukH_ket, map_smul, krawtchoukH_ket,
      smul_smul, inner_smul_right, krawtchoukKet_inner_ket] at h00
    simp [krawtchoukSecondPaperB, krawtchoukSecondLambdaMat] at h00; norm_num at h00
  · have hP := (krawtchoukSecondP_action 1 (Real.pi / 2) ha0 haπ).2.2.1 0
    have hmat := congrArg (fun x ↦ matInner (n := 2) x (krawtchoukSecondF 1 0)) hP
    have hfor := (isMatOrthonormal_iff (n := 2) (krawtchoukSecondF 1)).mp
      (krawtchoukSecondF_orthonormal 1)
    simp only [Fin.val_zero, zero_add, le_refl, ↓reduceDIte, lt_self_iff_false, add_matInner,
      smul_matInner, hfor, Fin.ext_iff, Nat.one_ne_zero, ↓reduceIte, mul_zero,
      zero_add, add_zero, mul_one] at hmat
    dsimp only [Ppi2, f] at h
    have hB00 := congr_fun (congr_fun (hmat.symm.trans h) 0) 0
    simp [krawtchoukSecondB, krawtchoukSecondPaperB, krawtchoukSecondLambdaMat,
      Real.cos_pi_div_two] at hB00
  · have hP := (krawtchoukSecondP_action 1 (Real.pi / 4) ha40 ha4π).2.2.1 1
    have hmat := congrArg (fun x ↦ matInner (n := 2) x (krawtchoukSecondF 1 0)) hP
    have hfor := (isMatOrthonormal_iff (n := 2) (krawtchoukSecondF 1)).mp
      (krawtchoukSecondF_orthonormal 1)
    simp only [Fin.val_one, show ¬ (1 + 1 ≤ 1) by omega, ↓reduceDIte, Nat.one_pos, add_matInner,
      smul_matInner, hfor, Fin.ext_iff, Fin.val_zero, Nat.one_ne_zero, Nat.sub_self, ↓reduceIte,
      mul_one, mul_zero, add_zero] at hmat
    dsimp only [Ppi4, f] at h
    have hA00 := congr_fun (congr_fun (hmat.symm.trans h) 0) 0
    simp only [krawtchoukSecondCorner_conjTranspose, krawtchoukSecondA, krawtchoukSecondPaperA,
      Fin.val_one, Nat.one_pos, ↓reduceIte, Matrix.add_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.diagonal_apply, zero_add, krawtchoukRhoMinus_def,
      Real.sin_pi_div_four, ← Complex.ofReal_mul] at hA00
    have hreal := Complex.ofReal_injective hA00
    norm_num at hreal
    have h3 : 0 < Real.sqrt 3 := by positivity
    have h2 : Real.sqrt 2 < 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith
  · change ⟪f 1 0, krawtchoukP 3 (Real.pi / 2) (f 0 1)⟫_ℂ = 0 at h
    rw [hf_val 1 0 rfl, hf_val 0 1 rfl, krawtchoukP_ket] at h
    simp only [Fin.val_zero, Fin.val_one, zero_add, show 0 + 1 * 2 + 1 ≤ 3 by omega, ↓reduceDIte,
      Nat.zero_lt_succ, inner_add_right, inner_smul_right, krawtchoukKet_inner_ket,
      Real.sin_pi_div_two, Real.cos_pi_div_two, one_mul, zero_mul, Complex.ofReal_zero] at h
    simp [krawtchoukRhoMinus_def] at h

end SecondBasisAndAction

/-! ### 2. Alternant Factorization, Invertibility Polynomial, and Inverse (`lines 816–840`) -/

section SecondAlternant

/-- Second $2 \times 2$ alternant matrix `L₂(j)` (`\eqref{eq:L-2nd-Krawt}`, `line 828`). -/
noncomputable def krawtchoukSecondL (N : ℕ) (a : ℝ) (j : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of
    ![![1, 1],
      ![(krawtchoukKNormalized (2 * N + 1) a (N + 1) j : ℂ),
        (krawtchoukKNormalized (2 * N + 1) a (N + 1) (j + N + 1) : ℂ)]]

/-- Diagonal weight matrix `D₂(j) = diag(w_j, w_{j+N+1})` (`line 856`). -/
noncomputable def krawtchoukSecondD (N : ℕ) (a : ℝ) (j : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![(krawtchoukWeight (2 * N + 1) (krawtchoukPParam a) j : ℂ),
    (krawtchoukWeight (2 * N + 1) (krawtchoukPParam a) (j + N + 1) : ℂ)]

/-- Second $2 \times 2$ block polynomial matrix `R'_k(j)`. -/
noncomputable def krawtchoukSecondR (N : ℕ) (a : ℝ) (k j : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of
    ![![(krawtchoukKNormalized (2 * N + 1) a k j : ℂ),
        (krawtchoukKNormalized (2 * N + 1) a k (j + N + 1) : ℂ)],
      ![(krawtchoukKNormalized (2 * N + 1) a (k + N + 1) j : ℂ),
        (krawtchoukKNormalized (2 * N + 1) a (k + N + 1) (j + N + 1) : ℂ)]]

/-- Matrix orthogonality weight `W₂(j) = (f_0, Φ'_j) (f_0, Φ'_j)^ᴴ` (`line 854`). -/
noncomputable def krawtchoukSecondWeightMat (N : ℕ) (a : ℝ) (ha0 : 0 < a) (haπ : a < Real.pi)
    (j : Fin (N + 1)) : Matrix (Fin 2) (Fin 2) ℂ :=
  mvopWeight (krawtchoukSecondF N 0) (krawtchoukSecondPhi N a ha0 haπ j)

/-- Spectral argument `θ₂(j) = (f_0, Φ'_j) α₂(j)^ᴴ (f_0, Φ'_j)⁻¹` (`lines 848, 857`). -/
noncomputable def krawtchoukSecondTheta (N : ℕ) (a : ℝ) (ha0 : 0 < a) (haπ : a < Real.pi)
    (j : Fin (N + 1)) : Matrix (Fin 2) (Fin 2) ℂ :=
  spectralTheta (krawtchoukSecondF N 0) (krawtchoukSecondPhi N a ha0 haπ j)
    (krawtchoukSecondAlpha N j)

/-- Equational definition of `krawtchoukSecondL`. -/
theorem krawtchoukSecondL_def (N : ℕ) (a : ℝ) (j : ℕ) :
    krawtchoukSecondL N a j = Matrix.of ![![1, 1],
      ![(krawtchoukKNormalized (2 * N + 1) a (N + 1) j : ℂ),
        (krawtchoukKNormalized (2 * N + 1) a (N + 1) (j + N + 1) : ℂ)]] := rfl

/-- Equational definition of `krawtchoukSecondD`. -/
theorem krawtchoukSecondD_def (N : ℕ) (a : ℝ) (j : ℕ) :
    krawtchoukSecondD N a j = Matrix.diagonal
      ![(krawtchoukWeight (2 * N + 1) (krawtchoukPParam a) j : ℂ),
        (krawtchoukWeight (2 * N + 1) (krawtchoukPParam a) (j + N + 1) : ℂ)] := rfl

/-- Equational definition of `krawtchoukSecondR`. -/
theorem krawtchoukSecondR_def (N : ℕ) (a : ℝ) (k j : ℕ) :
    krawtchoukSecondR N a k j = Matrix.of
      ![![(krawtchoukKNormalized (2 * N + 1) a k j : ℂ),
          (krawtchoukKNormalized (2 * N + 1) a k (j + N + 1) : ℂ)],
        ![(krawtchoukKNormalized (2 * N + 1) a (k + N + 1) j : ℂ),
          (krawtchoukKNormalized (2 * N + 1) a (k + N + 1) (j + N + 1) : ℂ)]] := rfl

/-- Equational definition of `krawtchoukSecondWeightMat`. -/
theorem krawtchoukSecondWeightMat_def (N : ℕ) (a : ℝ) (ha0 : 0 < a) (haπ : a < Real.pi)
    (j : Fin (N + 1)) :
    krawtchoukSecondWeightMat N a ha0 haπ j =
      mvopWeight (krawtchoukSecondF N 0) (krawtchoukSecondPhi N a ha0 haπ j) := rfl

private noncomputable def secondDsq (N : ℕ) (a : ℝ) (j : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![(Real.sqrt (krawtchoukWeight (2 * N + 1) (krawtchoukPParam a) j) : ℂ),
    (Real.sqrt (krawtchoukWeight (2 * N + 1) (krawtchoukPParam a) (j + N + 1)) : ℂ)]

private lemma secondDsq_isUnit (N : ℕ) {a : ℝ} (ha0 : 0 < a) (haπ : a < Real.pi)
    (j : Fin (N + 1)) : IsUnit (secondDsq N a j.1) := by
  have hp0 := krawtchoukPParam_pos ha0 haπ
  have hp1 := krawtchoukPParam_lt_one ha0 haπ
  rw [secondDsq, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, Fin.prod_univ_two,
    isUnit_iff_ne_zero]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr
      (krawtchoukWeight_pos hp0 hp1 (by have := j.2; omega))))
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr
      (krawtchoukWeight_pos hp0 hp1 (by have := j.2; omega))))

/-- Factorization `(f_k, Φ'_j) = R'_k(j) diag(√w_j, √w_{j+N+1})`, `W₂(j) = L₂(j) D₂(j) L₂(j)^ᴴ`,
determinant `det L₂(j) = h_{N+1}^{-1/2} (K_{N+1}(j+N+1) - K_{N+1}(j))`, and equivalence of
invertibility with `K_{N+1}(j+N+1) ≠ K_{N+1}(j)` (`lines 816–835`). -/
theorem krawtchoukSecond_alternant_factorization (N : ℕ) (a : ℝ) (ha0 : 0 < a) (haπ : a < Real.pi) :
    let m := 2 * N + 1
    let p := krawtchoukPParam a
    let f := krawtchoukSecondF N
    let Φ' := krawtchoukSecondPhi N a ha0 haπ
    (∀ k j : Fin (N + 1), matInner (n := 2) (f k) (Φ' j) =
      krawtchoukSecondR N a k.1 j.1 *
        Matrix.diagonal ![(Real.sqrt (krawtchoukWeight m p j.1) : ℂ),
          (Real.sqrt (krawtchoukWeight m p (j.1 + N + 1)) : ℂ)]) ∧
    (∀ j : Fin (N + 1), matInner (n := 2) (f 0) (Φ' j) =
      krawtchoukSecondL N a j.1 *
        Matrix.diagonal ![(Real.sqrt (krawtchoukWeight m p j.1) : ℂ),
          (Real.sqrt (krawtchoukWeight m p (j.1 + N + 1)) : ℂ)]) ∧
    (∀ j : Fin (N + 1), krawtchoukSecondWeightMat N a ha0 haπ j =
      krawtchoukSecondL N a j.1 * krawtchoukSecondD N a j.1 * (krawtchoukSecondL N a j.1)ᴴ) ∧
    (∀ j : ℕ, (krawtchoukSecondL N a j).det =
      (((Real.sqrt (krawtchoukNorm m p (N + 1)))⁻¹ *
        (scalarKrawtchoukPoly (N + 1) (j + N + 1) p m -
          scalarKrawtchoukPoly (N + 1) j p m) : ℝ) : ℂ)) ∧
    (∀ j : Fin (N + 1),
      (IsUnit (krawtchoukSecondL N a j.1) ↔
        scalarKrawtchoukPoly (N + 1) (j.1 + N + 1) p m ≠ scalarKrawtchoukPoly (N + 1) j.1 p m) ∧
      (IsUnit (matInner (n := 2) (f 0) (Φ' j)) ↔
        scalarKrawtchoukPoly (N + 1) (j.1 + N + 1) p m ≠
          scalarKrawtchoukPoly (N + 1) j.1 p m)) := by
  intro m p f Φ'
  have hp0 := krawtchoukPParam_pos ha0 haπ
  have hp1 := krawtchoukPParam_lt_one ha0 haπ
  have hR : ∀ k j : Fin (N + 1), matInner (n := 2) (f k) (Φ' j) =
      krawtchoukSecondR N a k.1 j.1 * secondDsq N a j.1 := fun k j ↦ by
    ext r s
    rw [matInner_fun_apply, secondDsq, Matrix.mul_diagonal, ← inner_conj_symm]
    simp only [f, Φ', krawtchoukSecondF_apply, krawtchoukSecondPhi_apply,
      krawtchoukKet_inner_krawtchoukPhi_sqrt, Complex.conj_ofReal]
    fin_cases r <;> fin_cases s <;>
      simp [krawtchoukSecondR, krawtchoukKNormalized_def, add_assoc, mul_comm, mul_left_comm]
  have hL0 : ∀ j : ℕ, krawtchoukSecondR N a 0 j = krawtchoukSecondL N a j := fun j ↦ by
    ext r s; fin_cases r <;> fin_cases s <;>
      simp [krawtchoukSecondR, krawtchoukSecondL, krawtchoukKNormalized_def, krawtchoukNorm_def]
  have hW : ∀ j : Fin (N + 1), krawtchoukSecondWeightMat N a ha0 haπ j =
      krawtchoukSecondL N a j.1 * krawtchoukSecondD N a j.1 * (krawtchoukSecondL N a j.1)ᴴ :=
    fun j ↦ by
      rw [krawtchoukSecondWeightMat, mvopWeight_def, hR 0 j, Fin.val_zero, hL0, conjTranspose_mul]
      have hw0 : 0 ≤ krawtchoukWeight m p j.1 :=
        (krawtchoukWeight_pos hp0 hp1 (by have := j.2; omega)).le
      have hw1 : 0 ≤ krawtchoukWeight m p (j.1 + N + 1) :=
        (krawtchoukWeight_pos hp0 hp1 (by have := j.2; omega)).le
      have hD : secondDsq N a j.1 * (secondDsq N a j.1)ᴴ = krawtchoukSecondD N a j.1 := by
        ext r s; fin_cases r <;> fin_cases s <;>
          simp only [secondDsq, krawtchoukSecondD, Matrix.mul_apply, Fin.sum_univ_two,
            conjTranspose_apply, Matrix.diagonal_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceEq,
            ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, map_zero, mul_zero, zero_mul,
            add_zero, zero_add, RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
        · exact congrArg Complex.ofReal (Real.mul_self_sqrt hw0)
        · exact congrArg Complex.ofReal (Real.mul_self_sqrt hw1)
      rw [mul_assoc (krawtchoukSecondL N a j.1), ← mul_assoc (secondDsq N a j.1), hD]; noncomm_ring
  have hdet : ∀ j : ℕ, (krawtchoukSecondL N a j).det =
      (((Real.sqrt (krawtchoukNorm m p (N + 1)))⁻¹ *
        (scalarKrawtchoukPoly (N + 1) (j + N + 1) p m -
          scalarKrawtchoukPoly (N + 1) j p m) : ℝ) : ℂ) := fun j ↦ by
    rw [krawtchoukSecondL, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
      krawtchoukKNormalized_def, p, m, ← Complex.ofReal_sub]
    congr 1; ring
  refine ⟨hR, fun j ↦ by have h := hR 0 j; dsimp only [secondDsq] at h; simpa [hL0] using h,
    hW, hdet, fun j ↦ ?_⟩
  have hn : (Real.sqrt (krawtchoukNorm m p (N + 1)))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_ne_zero'.mpr (krawtchoukNorm_pos hp0 hp1 (by omega)))
  have hL_iff : IsUnit (krawtchoukSecondL N a j.1) ↔
      scalarKrawtchoukPoly (N + 1) (j.1 + N + 1) p m ≠ scalarKrawtchoukPoly (N + 1) j.1 p m := by
    rw [Matrix.isUnit_iff_isUnit_det, hdet, isUnit_iff_ne_zero, Complex.ofReal_ne_zero,
      mul_ne_zero_iff, sub_ne_zero]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hn, h⟩⟩
  refine ⟨hL_iff, ?_⟩
  rw [hR 0 j, Fin.val_zero, hL0, Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, isUnit_iff_ne_zero,
    mul_ne_zero_iff, and_iff_left ((isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
      (secondDsq_isUnit N ha0 haπ j)))), ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
  exact hL_iff

/-- Explicit inverse `L₂(j)⁻¹` (`line 836`) whenever `K_{N+1}(j+N+1) ≠ K_{N+1}(j)`. -/
theorem krawtchoukSecondL_inv_eq (N : ℕ) (a : ℝ) (ha0 : 0 < a) (haπ : a < Real.pi) (j : ℕ)
    (hdiff : scalarKrawtchoukPoly (N + 1) (j + N + 1) (krawtchoukPParam a) (2 * N + 1) ≠
      scalarKrawtchoukPoly (N + 1) j (krawtchoukPParam a) (2 * N + 1)) :
    let m := 2 * N + 1
    let p := krawtchoukPParam a
    let hN1 := krawtchoukNorm m p (N + 1)
    (krawtchoukSecondL N a j)⁻¹ =
      (((scalarKrawtchoukPoly (N + 1) (j + N + 1) p m -
          scalarKrawtchoukPoly (N + 1) j p m)⁻¹ : ℝ) : ℂ) •
        Matrix.of
          ![![(scalarKrawtchoukPoly (N + 1) (j + N + 1) p m : ℂ), (-Real.sqrt hN1 : ℂ)],
            ![(-scalarKrawtchoukPoly (N + 1) j p m : ℂ), (Real.sqrt hN1 : ℂ)]] := by
  intro m p hN1
  refine Matrix.inv_eq_right_inv ?_
  have hp0 := krawtchoukPParam_pos ha0 haπ
  have hp1 := krawtchoukPParam_lt_one ha0 haπ
  have hsqrt : Real.sqrt hN1 ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (krawtchoukNorm_pos hp0 hp1 (by omega))
  have hsub : scalarKrawtchoukPoly (N + 1) (j + N + 1) p m -
      scalarKrawtchoukPoly (N + 1) j p m ≠ 0 := sub_ne_zero.mpr hdiff
  rw [krawtchoukSecondL]
  ext r s
  rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases r <;> fin_cases s <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.one_apply, ↓reduceIte, Fin.reduceEq, krawtchoukKNormalized_def,
      one_mul] <;>
    simp only [← Complex.ofReal_one, ← Complex.ofReal_zero, ← Complex.ofReal_neg,
      ← Complex.ofReal_mul, ← Complex.ofReal_add] <;>
    refine congrArg Complex.ofReal ?_ <;> dsimp only [m, p, hN1] at hsub hsqrt ⊢ <;>
    field_simp [hsub, hsqrt] <;> ring

/-- Polynomial in `t = 1 / p` representing
`K_{N+1}(j + N + 1; p, 2N + 1) - K_{N+1}(j; p, 2N + 1)`. -/
noncomputable def krawtchoukSecondDetPoly (N j : ℕ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range (N + 2),
    Polynomial.C ((-1 : ℝ) ^ i *
      (((j + N + 1).choose i : ℝ) - (j.choose i : ℝ)) * ((N + 1).choose i : ℝ) /
      ((2 * N + 1).choose i : ℝ)) * Polynomial.X ^ i

/-- Evaluation `(krawtchoukSecondDetPoly N j).eval (1 / p) = K_{N+1}(j + N + 1) - K_{N+1}(j)`
for `p ≠ 0` (`line 826`). -/
theorem krawtchoukSecondDetPoly_eval (N j : ℕ) {p : ℝ} (hp : p ≠ 0) :
    (krawtchoukSecondDetPoly N j).eval (1 / p) =
      scalarKrawtchoukPoly (N + 1) (j + N + 1) p (2 * N + 1) -
        scalarKrawtchoukPoly (N + 1) j p (2 * N + 1) := by
  rw [krawtchoukSecondDetPoly, eval_finsetSum,
    scalarKrawtchoukPoly_eq_sum p (by omega : N + 1 ≤ 2 * N + 1),
    scalarKrawtchoukPoly_eq_sum p (by omega : N + 1 ≤ 2 * N + 1), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, _root_.one_div_pow]
  have hpi : p ^ i ≠ 0 := pow_ne_zero i hp
  field_simp

/-- `krawtchoukSecondDetPoly N j` has exact degree `N + 1` and is therefore nonzero (`line 826`),
so `L₂(j)` is invertible outside finitely many `p`. -/
theorem krawtchoukSecondDetPoly_natDegree (N j : ℕ) :
    (krawtchoukSecondDetPoly N j).natDegree = N + 1 ∧ krawtchoukSecondDetPoly N j ≠ 0 := by
  have hlt : j.choose (N + 1) < (j + N + 1).choose (N + 1) := by
    by_cases hj : j < N + 1
    · rw [Nat.choose_eq_zero_of_lt hj]; exact Nat.choose_pos (by omega)
    · have h1 := Nat.choose_le_choose (N + 1) (by omega : j ≤ j + N)
      have h2 : (j + N).choose (N + 1) < (j + N + 1).choose (N + 1) := by
        rw [Nat.choose_succ_succ (j + N) N]; exact lt_add_of_pos_left _ (Nat.choose_pos (by omega))
      exact lt_of_le_of_lt h1 h2
  have hc_ne : (krawtchoukSecondDetPoly N j).coeff (N + 1) ≠ 0 := by
    rw [krawtchoukSecondDetPoly, finsetSum_coeff, Finset.sum_eq_single (N + 1)]
    · rw [coeff_C_mul_X_pow]
      simp only [↓reduceIte, Nat.choose_self, Nat.cast_one, mul_one]
      refine div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
        (sub_ne_zero.mpr ((Nat.cast_lt (α := ℝ)).mpr hlt).ne')) ?_
      exact Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : N + 1 ≤ 2 * N + 1)).ne'
    · intro i _ hi; rw [coeff_C_mul_X_pow]; simp [hi.symm]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have hle : (krawtchoukSecondDetPoly N j).natDegree ≤ N + 1 := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    rw [krawtchoukSecondDetPoly, finsetSum_coeff]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [coeff_C_mul_X_pow]
    simp only [show k ≠ i by have := Finset.mem_range.mp hi; omega, ↓reduceIte]
  exact ⟨le_antisymm hle (le_natDegree_of_ne_zero hc_ne), fun h ↦ by simp [h] at hc_ne⟩

/-- Witness of the finite exceptional locus (`line 834`): at `N = 1, j = 0, a = 2π/3` (`p = 1/4`),
`K_2(2; 1/4, 3) = K_2(0; 1/4, 3)`, so `(krawtchoukSecondL 1 (2 * Real.pi / 3) 0).det = 0`. -/
theorem krawtchoukSecondL_singular_witness :
    let a := 2 * Real.pi / 3
    let ha0 : 0 < a := by positivity
    let haπ : a < Real.pi := by dsimp [a]; linarith [Real.pi_pos]
    scalarKrawtchoukPoly 2 2 (krawtchoukPParam a) 3 =
      scalarKrawtchoukPoly 2 0 (krawtchoukPParam a) 3 ∧
    (krawtchoukSecondL 1 a 0).det = 0 ∧
    ¬ IsUnit (matInner (n := 2) (krawtchoukSecondF 1 0)
      (krawtchoukSecondPhi 1 a ha0 haπ 0)) := by
  intro a ha0 haπ
  have hp : krawtchoukPParam a = 1 / 4 := by
    rw [krawtchoukPParam_def, show a = Real.pi - Real.pi / 3 by dsimp [a]; ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]; norm_num
  have hk : scalarKrawtchoukPoly 2 2 (krawtchoukPParam a) 3 =
      scalarKrawtchoukPoly 2 0 (krawtchoukPParam a) 3 := by
    rw [hp, scalarKrawtchoukPoly_eq_sum (1 / 4) (by decide),
      scalarKrawtchoukPoly_eq_sum (1 / 4) (by decide), Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
  refine ⟨hk, ?_, ?_⟩
  · simpa [hk] using (krawtchoukSecond_alternant_factorization 1 a ha0 haπ).2.2.2.1 0
  · rw [(krawtchoukSecond_alternant_factorization 1 a ha0 haπ).2.2.2.2 0 |>.2]; simp [hk]

/-- Nonsingular witness (`a = π/2`, `p = 1/2`): at `N = 1, a = π/2`, `K_2(j+2) - K_2(j) ≠ 0`
for every `j : Fin 2`. -/
theorem krawtchoukSecondL_nonsingular_pi_div_two (j : Fin 2) :
    scalarKrawtchoukPoly 2 (j.1 + 2) (krawtchoukPParam (Real.pi / 2)) 3 ≠
      scalarKrawtchoukPoly 2 j.1 (krawtchoukPParam (Real.pi / 2)) 3 := by
  have hp : krawtchoukPParam (Real.pi / 2) = 1 / 2 := by
    simp [krawtchoukPParam_def, Real.cos_pi_div_two]
  rw [hp, scalarKrawtchoukPoly_eq_sum (1 / 2) (by decide),
    scalarKrawtchoukPoly_eq_sum (1 / 2) (by decide)]
  fin_cases j <;> simp [Finset.sum_range_succ] <;> norm_num

end SecondAlternant

/-! ### 3. Unconditional Orthogonality and Conditional `Π'_k` (`lines 843–858`) -/

section SecondOrthogonality

/-- Unconditional Parseval orthogonality on `(f_k)` and `(Φ'_j)` (`line 854` inner-product form). -/
theorem krawtchoukSecond_parseval_orthogonality (N : ℕ) (a : ℝ) (ha0 : 0 < a) (haπ : a < Real.pi)
    (k l : Fin (N + 1)) :
    (∑ j : Fin (N + 1),
      matInner (n := 2) (krawtchoukSecondF N k) (krawtchoukSecondPhi N a ha0 haπ j) *
        (matInner (n := 2) (krawtchoukSecondF N l)
          (krawtchoukSecondPhi N a ha0 haπ j))ᴴ) =
      if k = l then 1 else 0 :=
  matInner_parseval_fin (krawtchoukSecondF N) (krawtchoukSecondPhi N a ha0 haπ)
    (krawtchoukSecondF_orthonormal N) (krawtchoukSecondPhi_orthonormal N a ha0 haπ) k l

/-- Conditional MVOP orthogonality, spectral argument `θ₂(j)`, interior 3TR (`0 < k < N`), and
`k = 0` corner-coupled identity (`lines 843–858`) whenever `K_{N+1}(j+N+1) ≠ K_{N+1}(j)`. -/
theorem krawtchoukSecond_orthogonality (N : ℕ) (a : ℝ) (ha0 : 0 < a) (haπ : a < Real.pi)
    (hnondeg : ∀ j : Fin (N + 1),
      scalarKrawtchoukPoly (N + 1) (j.1 + N + 1) (krawtchoukPParam a) (2 * N + 1) ≠
        scalarKrawtchoukPoly (N + 1) j.1 (krawtchoukPParam a) (2 * N + 1)) :
    let f := krawtchoukSecondF N
    let Φ' := krawtchoukSecondPhi N a ha0 haπ
    let Pi' : Fin (N + 1) → Fin (N + 1) → Matrix (Fin 2) (Fin 2) ℂ :=
      fun k j ↦ krawtchoukSecondR N a k.1 j.1 * (krawtchoukSecondL N a j.1)⁻¹
    (∀ k j : Fin (N + 1),
      Pi' k j = matInner (n := 2) (f k) (Φ' j) * (matInner (n := 2) (f 0) (Φ' j))⁻¹) ∧
    (∀ k l : Fin (N + 1),
      (∑ j : Fin (N + 1), Pi' k j * krawtchoukSecondWeightMat N a ha0 haπ j * (Pi' l j)ᴴ) =
        if k = l then 1 else 0) ∧
    (∀ j : Fin (N + 1), krawtchoukSecondTheta N a ha0 haπ j =
      krawtchoukSecondL N a j.1 * krawtchoukSecondAlpha N j *
        (krawtchoukSecondL N a j.1)⁻¹) ∧
    (∀ (k j : Fin (N + 1)), 0 < k.1 → (hkN : k.1 < N) →
      (krawtchoukSecondA N a ⟨k.1 + 1, by omega⟩)ᴴ * Pi' ⟨k.1 + 1, by omega⟩ j +
        krawtchoukSecondB N a k * Pi' k j +
        krawtchoukSecondA N a k * Pi' ⟨k.1 - 1, by omega⟩ j =
        Pi' k j * krawtchoukSecondTheta N a ha0 haπ j) ∧
    (∀ (hN : 1 ≤ N) (j : Fin (N + 1)),
      (krawtchoukSecondA N a ⟨1, by omega⟩)ᴴ * Pi' ⟨1, by omega⟩ j +
        krawtchoukSecondB N a 0 +
        krawtchoukSecondCorner N a * Pi' ⟨N, Nat.lt_succ_self N⟩ j =
        krawtchoukSecondTheta N a ha0 haπ j) := by
  intro f Φ' Pi'
  obtain ⟨hR, h0, _, _, hiff⟩ := krawtchoukSecond_alternant_factorization N a ha0 haπ
  have hRd : ∀ k j : Fin (N + 1),
      matInner (n := 2) (f k) (Φ' j) = krawtchoukSecondR N a k.1 j.1 * secondDsq N a j.1 := hR
  have h0d : ∀ j : Fin (N + 1),
      matInner (n := 2) (f 0) (Φ' j) = krawtchoukSecondL N a j.1 * secondDsq N a j.1 := h0
  have hL_unit (j : Fin (N + 1)) := (hiff j).1.mpr (hnondeg j)
  have h0_det (j : Fin (N + 1)) :=
    (Matrix.isUnit_iff_isUnit_det _).mp ((hiff j).2.mpr (hnondeg j))
  have hαh : ∀ j : Fin (N + 1), (krawtchoukSecondAlpha N j)ᴴ = krawtchoukSecondAlpha N j :=
    fun j ↦ by ext r c; fin_cases r <;> fin_cases c <;> simp [krawtchoukSecondAlpha]
  have hPi_eq : ∀ k j : Fin (N + 1),
      Pi' k j = matInner (n := 2) (f k) (Φ' j) * (matInner (n := 2) (f 0) (Φ' j))⁻¹ := fun k j ↦ by
    dsimp only [Pi']
    rw [hRd k j, h0d j, Matrix.nonsing_inv_eq_ringInverse, Matrix.nonsing_inv_eq_ringInverse,
      Ring.inverse_mul (Or.inl (hL_unit j)),
      ← mul_assoc (krawtchoukSecondR N a k.1 j.1 * secondDsq N a j.1),
      mul_assoc (krawtchoukSecondR N a k.1 j.1),
      Ring.mul_inverse_cancel _ (secondDsq_isUnit N ha0 haπ j), mul_one]
  have hfac : ∀ k j : Fin (N + 1),
      matInner (n := 2) (f k) (Φ' j) = Pi' k j * matInner (n := 2) (f 0) (Φ' j) := fun k j ↦ by
    rw [hPi_eq k j, mul_assoc, Matrix.nonsing_inv_mul _ (h0_det j), mul_one]
  have hθ_eq : ∀ j : Fin (N + 1), krawtchoukSecondTheta N a ha0 haπ j =
      krawtchoukSecondL N a j.1 * krawtchoukSecondAlpha N j *
        (krawtchoukSecondL N a j.1)⁻¹ := fun j ↦ by
    have hcomm : secondDsq N a j.1 * krawtchoukSecondAlpha N j =
        krawtchoukSecondAlpha N j * secondDsq N a j.1 := by
      ext r c; fin_cases r <;> fin_cases c <;> simp [secondDsq, krawtchoukSecondAlpha, mul_comm]
    have hinv_D : secondDsq N a j.1 * krawtchoukSecondAlpha N j *
        Ring.inverse (secondDsq N a j.1) = krawtchoukSecondAlpha N j := by
      rw [hcomm, mul_assoc, Ring.mul_inverse_cancel _ (secondDsq_isUnit N ha0 haπ j), mul_one]
    change matInner (n := 2) (f 0) (Φ' j) * (krawtchoukSecondAlpha N j)ᴴ *
      Ring.inverse (matInner (n := 2) (f 0) (Φ' j)) = _
    rw [h0d j, hαh j, Ring.inverse_mul (Or.inl (hL_unit j)), Matrix.nonsing_inv_eq_ringInverse,
      ← mul_assoc (krawtchoukSecondL N a j.1 * secondDsq N a j.1 * krawtchoukSecondAlpha N j),
      mul_assoc (krawtchoukSecondL N a j.1), mul_assoc (krawtchoukSecondL N a j.1), hinv_D]
  obtain ⟨hPself, hPeig, hPf, _⟩ := krawtchoukSecondP_action N a ha0 haπ
  have hcancel (j : Fin (N + 1)) (X : Matrix (Fin 2) (Fin 2) ℂ) :
      X * matInner (n := 2) (f 0) (Φ' j) * (matInner (n := 2) (f 0) (Φ' j))⁻¹ = X := by
    rw [mul_assoc, Matrix.mul_nonsing_inv _ (h0_det j), mul_one]
  have hcancel' (j : Fin (N + 1)) (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
      X * (Y * matInner (n := 2) (f 0) (Φ' j)) * (matInner (n := 2) (f 0) (Φ' j))⁻¹ = X * Y := by
    rw [← mul_assoc, hcancel j]
  refine ⟨hPi_eq, fun k l ↦ ?_, hθ_eq, fun k j hk0 hkN ↦ ?_, fun hN j ↦ ?_⟩
  · rw [← krawtchoukSecond_parseval_orthogonality N a ha0 haπ k l]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hfac k j, hfac l j, krawtchoukSecondWeightMat, mvopWeight_def]
    have hcm : (Pi' l j * matInner (n := 2) (f 0) (Φ' j))ᴴ =
        (matInner (n := 2) (f 0) (Φ' j))ᴴ * (Pi' l j)ᴴ := conjTranspose_mul _ _
    change Pi' k j * (matInner (n := 2) (f 0) (Φ' j) * (matInner (n := 2) (f 0) (Φ' j))ᴴ) *
        (Pi' l j)ᴴ =
      (Pi' k j * matInner (n := 2) (f 0) (Φ' j)) * (Pi' l j * matInner (n := 2) (f 0) (Φ' j))ᴴ
    rw [hcm]; simp only [mul_assoc]
  · have hadj := hPself (f k) (Φ' j)
    rw [hPf k, hPeig j] at hadj
    simp only [hk0, Nat.succ_le_of_lt hkN, ↓reduceDIte, add_matInner, smul_matInner,
      matInner_smul_right] at hadj
    rw [hfac k j, hfac ⟨k.1 + 1, by omega⟩ j, hfac ⟨k.1 - 1, by omega⟩ j] at hadj
    have hmul := congrArg (· * (matInner (n := 2) (f 0) (Φ' j))⁻¹) hadj
    rw [add_mul, add_mul, hcancel' j, hcancel' j, hcancel' j,
      mul_assoc (Pi' k j) (matInner (n := 2) (f 0) (Φ' j)),
      mul_assoc (Pi' k j) _ ((matInner (n := 2) (f 0) (Φ' j))⁻¹)] at hmul
    simpa only [krawtchoukSecondTheta, spectralTheta_def, Matrix.nonsing_inv_eq_ringInverse] using
      hmul
  · have hadj := hPself (f 0) (Φ' j)
    rw [hPf 0, hPeig j] at hadj
    simp only [Fin.val_zero, zero_add, hN, ↓reduceDIte, lt_self_iff_false, add_matInner,
      smul_matInner, matInner_smul_right] at hadj
    rw [hfac ⟨1, by omega⟩ j, hfac ⟨N, Nat.lt_succ_self N⟩ j] at hadj
    have hmul := congrArg (· * (matInner (n := 2) (f 0) (Φ' j))⁻¹) hadj
    rw [add_mul, add_mul, hcancel' j, hcancel j, hcancel' j] at hmul
    simpa only [krawtchoukSecondTheta, spectralTheta_def, Matrix.nonsing_inv_eq_ringInverse] using
      hmul

end SecondOrthogonality

end Papers.arxiv_2510_25948
