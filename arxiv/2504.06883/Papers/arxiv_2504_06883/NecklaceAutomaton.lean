module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans-Thomas Elze, "The Dirac Equation, Mass
   and Arithmetic by Permutations of Automaton States", arXiv:2504.06883 (v1),
   https://arxiv.org/abs/2504.06883v1, DOI: https://doi.org/10.3390/e27040395. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_06883.NecklaceOperators
public import Papers.arxiv_2504_06883.DiscreteDirac

import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# Scattering Operator and Necklace-of-Necklaces Dirac Cellular Automaton

Formalizes the controlled transverse shift operators, the simultaneous inverted-bracket pairing
$]\cdots[$, the local and global scattering operators $\hat{\mathcal{M}}(k)$ and
$\prod_{k=1}^S \hat{\mathcal{M}}(k)$, the commuting exponential Hamiltonian representation, the
longitudinal kinetic shift operator $\hat U_{\mathrm{kin}}$ and its polynomial Hamiltonian
$\hat H_{\mathrm{kin}}$, the full deterministic $1+1$-dimensional Dirac cellular automaton update,
spin conservation and non-wrapping integer Dirac simulation, and the concrete $S = 3$ torus
scattering/transport examples for Hans-Thomas Elze, *"The Dirac Equation, Mass and Arithmetic by
Permutations of Automaton States"* (`arXiv:2504.06883v1`), verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2504_06883.controlledShiftOp`,
  `Papers.arxiv_2504_06883.evenControlledShiftOp`,
  `Papers.arxiv_2504_06883.oddControlledShiftOp`: controlled transverse shift operators
  $(\hat U_\perp(2k))^{+\hat L(2k+1)}$ and $(\hat U_\perp(2k+1))^{-\hat L(2k)}$, single-spin-up
  modular addition/subtraction, sublattice commutativity, and non-equivalence of consecutive
  application.
- `Papers.arxiv_2504_06883.evenOddNecklaceEquiv`,
  `Papers.arxiv_2504_06883.invertedBracketOp`,
  `Papers.arxiv_2504_06883.scatteringOp`,
  `Papers.arxiv_2504_06883.totalScatteringOp`: even/odd sublattice necklace decomposition,
  simultaneous inverted-bracket operator pairing $]\cdots[$, local bond scattering operator
  $\hat{\mathcal{M}}(k)$, pairwise commutativity across bonds, and global inverted-bracket
  factorization.
- `Papers.arxiv_2504_06883.qubitOpMatrix_evenControlledShiftOp_prod_eq_exp`,
  `Papers.arxiv_2504_06883.qubitOpMatrix_oddControlledShiftOp_prod_eq_exp`,
  `Papers.arxiv_2504_06883.totalScatteringOp_eq_invertedBracketOp_exp`: exact exponential
  representation $\exp(\mp i T \sum_k \hat H_\perp \hat L)$ of the global scattering operator.
- `Papers.arxiv_2504_06883.kineticPerm`, `Papers.arxiv_2504_06883.kineticEvolutionOp`,
  `Papers.arxiv_2504_06883.kineticHamiltonian`, `Papers.arxiv_2504_06883.diracAutomatonOp`:
  whole-necklace chiral shift $\hat U_{\mathrm{kin}}$, nearest-neighbor exchange factorization,
  polynomial Hamiltonian $\hat H_{\mathrm{kin}}$, exact deterministic Dirac cellular automaton
  evolution `diracAutomatonOp_chiralNecklaceKet` and `diracAutomatonOp_pow_chiralNecklaceKet`,
  backward uniqueness, spin-count conservation, and non-wrapping integer Dirac simulation.

## Source correspondence

- `entropy-3548001.tex` (`arXiv:2504.06883v1`):
  - `\label{rhsLmoverm}`, `\label{L2k+1}` (Section 2.2.1,
    lines 468--494): `controlledShiftOp`, `evenControlledShiftOp`, `oddControlledShiftOp`,
    `evenControlledShiftOp_necklaceKet`, `oddControlledShiftOp_necklaceKet`,
    `commute_evenControlledShiftOp`, `commute_oddControlledShiftOp`,
    `odd_mul_even_controlledShiftOp_one_ne`, `even_mul_odd_controlledShiftOp_one_ne`.
  - `\label{scatteringopk}` (Section 2.2.1, lines 495--518): `evenOddNecklaceEquiv`,
    `invertedBracketOp`, `invertedBracketOp_ket_of_even_odd`, `scatteringOp`, `totalScatteringOp`,
    `scatteringOp_necklaceKet`, `commute_scatteringOp`, `totalScatteringOp_chiralNecklaceKet`,
    `totalScatteringOp_eq_invertedBracketOp`.
  - `\label{scatteringopk1}` (Section 2.2.1, lines 519--533):
    `qubitOpMatrix_controlledShiftOp_eq_exp`,
    `qubitOpMatrix_evenControlledShiftOp_prod_eq_exp`,
    `qubitOpMatrix_oddControlledShiftOp_prod_eq_exp`,
    `totalScatteringOp_eq_invertedBracketOp_exp`.
  - `\label{onestepup}`, `\label{DiracCA}` (Section 2.2.1, lines 535--573) and
    Discussion (Section 3, lines 607--611): `kineticPerm`, `kineticEvolutionOp`,
    `kineticEvolutionOp_eq_prod_spinExchangeOp`, `kineticEvolutionOp_pow_self`,
    `kineticHamiltonian`, `isHermitian_kineticHamiltonian`, `kineticHamiltonian_mem_adjoin`,
    `exp_neg_I_smul_kineticHamiltonian`, `kineticEvolutionOp_chiralNecklaceKet`,
    `diracAutomatonOp`, `diracAutomatonOp_chiralNecklaceKet`,
    `diracAutomatonOp_pow_chiralNecklaceKet`, `existsUnique_chiralNecklaceKet_diracAutomatonOp`,
    `torusSpinUpCount`, `torusSpinDownCount`, `torusSpinUpCount_diracAutomatonOp_pow`,
    `torusSpinDownCount_diracAutomatonOp_pow`, `intChiralToMod`,
    `transversePosOp_diracAutomatonOp_pow_odd`, `transversePosOp_diracAutomatonOp_pow_even`.
  - `\label{appendixa.3}`, `\label{fig3}` (Appendix A.3, lines 839--865):
    `scatteringOp_three_heavyDot`, `diracAutomatonOp_three_heavyDot`,
    `zmod_seven_cross_wrap_valMinAbs`, `scatteringOp_three_cross`,
    `diracAutomatonOp_three_cross`, `diracAutomatonOp_three_concrete_examples`.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2504_06883

open QuantumInformation

private lemma qubitOp_ext_ket {n : ℕ} {A B : QubitSpace n →ₗ[ℂ] QubitSpace n}
    (h : ∀ x : Fin n → Bool, A (ket x) = B (ket x)) : A = B :=
  qubitOpMatrix_injective (Matrix.ext fun y x ↦ by
    rw [qubitOpMatrix_apply, qubitOpMatrix_apply, h x])

private lemma qubitOpMatrix_list_prod_aux {n : ℕ}
    (L : List (QubitSpace n →ₗ[ℂ] QubitSpace n)) :
    qubitOpMatrix L.prod = (L.map qubitOpMatrix).prod := by
  induction L with
  | nil => simp
  | cons A As ih => rw [List.prod_cons, List.map_cons, List.prod_cons, qubitOpMatrix_mul, ih]

/-! ### Section 1: Controlled Transverse Shift Operators -/

/-- Controlled transverse shift operator $(\hat U_\perp(i))^{\mathrm{sgn} \cdot \hat L(j)}$ acting
on computational-basis kets $|x\rangle$ by shifting longitudinal necklace `i` by
`sgn * transversePosVal S j x`. -/
noncomputable def controlledShiftOp (S : ℕ) (i j : Fin (2 * S)) (sgn : ℤ) :
    NecklaceSpace S →ₗ[ℂ] NecklaceSpace S :=
  matrixToQubitOp (Matrix.of fun y x ↦
    (transverseShiftZPow S i (sgn * transversePosVal S j x) (ket x)).ofLp y)
theorem controlledShiftOp_def (S : ℕ) (i j : Fin (2 * S)) (sgn : ℤ) :
    controlledShiftOp S i j sgn = matrixToQubitOp (Matrix.of fun y x ↦
      (transverseShiftZPow S i (sgn * transversePosVal S j x) (ket x)).ofLp y) := by rfl

/-- Action of `controlledShiftOp` on any computational-basis ket `ket x`. -/
@[simp, grind =] theorem controlledShiftOp_ket (S : ℕ) (i j : Fin (2 * S)) (sgn : ℤ)
    (x : Fin (necklaceNumQubits S) → Bool) :
    controlledShiftOp S i j sgn (ket x) =
      transverseShiftZPow S i (sgn * transversePosVal S j x) (ket x) := by
  ext y; rw [controlledShiftOp_def, matrixToQubitOp_ket]; rfl

/-- Action of `controlledShiftOp` on single-spin-up kets adds `sgn * pos j` modulo $2S + 1$ to
`pos i`. -/
@[simp] theorem controlledShiftOp_necklaceKet (S : ℕ) (i j : Fin (2 * S)) (sgn : ℤ)
    (pos : Fin (2 * S) → ZMod (2 * S + 1)) :
    controlledShiftOp S i j sgn (necklaceKet S pos) =
      necklaceKet S (Function.update pos i (pos i + (sgn : ZMod (2 * S + 1)) * pos j)) := by
  rw [necklaceKet_def, controlledShiftOp_ket, transversePosVal_encodeNecklace,
    ← necklaceKet_def, transverseShiftZPow_necklaceKet]
  congr 3; rw [Int.cast_mul, ZMod.coe_valMinAbs]

private lemma transversePosVal_comp_transverseShiftPerm_zpow_ne {S : ℕ} {i j : Fin (2 * S)}
    (hij : j ≠ i) (z : ℤ) (x : Fin (necklaceNumQubits S) → Bool) :
    transversePosVal S j (x ∘ ((transverseShiftPerm S i) ^ z).symm) =
      transversePosVal S j x := by
  rw [transversePosVal_def, transversePosVal_def]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hsymm : (((transverseShiftPerm S i) ^ z).symm) (necklaceSite S j l) =
      necklaceSite S j l := by
    change ((transverseShiftPerm S i ^ z)⁻¹) (necklaceSite S j l) = necklaceSite S j l
    rw [← zpow_neg, transverseShiftPerm_zpow_necklaceSite_ne hij]
  rw [Function.comp_apply, hsymm]

/-- Two controlled transverse shift operators commute whenever neither target necklace coincides
with the other's control necklace. -/
theorem commute_controlledShiftOp {S : ℕ} {i₁ j₁ i₂ j₂ : Fin (2 * S)}
    (h₁₂ : i₁ ≠ j₂) (h₂₁ : i₂ ≠ j₁) (sgn₁ sgn₂ : ℤ) :
    Commute (controlledShiftOp S i₁ j₁ sgn₁) (controlledShiftOp S i₂ j₂ sgn₂) := by
  rw [Commute, SemiconjBy]; refine qubitOp_ext_ket fun x ↦ ?_
  have hz₁ := transversePosVal_comp_transverseShiftPerm_zpow_ne h₂₁.symm
    (sgn₂ * transversePosVal S j₂ x) x
  have hz₂ := transversePosVal_comp_transverseShiftPerm_zpow_ne h₁₂.symm
    (sgn₁ * transversePosVal S j₁ x) x
  simp only [mul_apply_eq_comp, controlledShiftOp_ket]
  conv_lhs => arg 2; rw [transverseShiftZPow_def, sitePermOp_ket]
  conv_rhs => arg 2; rw [transverseShiftZPow_def, sitePermOp_ket]
  rw [controlledShiftOp_ket, controlledShiftOp_ket, hz₁, hz₂, ← sitePermOp_ket,
    ← transverseShiftZPow_def, ← sitePermOp_ket, ← transverseShiftZPow_def, ← mul_apply_eq_comp,
    ← mul_apply_eq_comp, (commute_transverseShiftZPow S i₁ i₂ _ _).eq]

/-- Even-sublattice controlled shift operator $(\hat U_\perp(2k))^{+\hat L(2k+1)}$ conditioned on
the right-neighbor odd transverse necklace. -/
noncomputable def evenControlledShiftOp (S : ℕ) [NeZero S] (k : ZMod S) :
    NecklaceSpace S →ₗ[ℂ] NecklaceSpace S :=
  controlledShiftOp S (evenChainSite S k) (oddChainSite S (k + 1)) 1
theorem evenControlledShiftOp_def (S : ℕ) [NeZero S] (k : ZMod S) :
    evenControlledShiftOp S k =
      controlledShiftOp S (evenChainSite S k) (oddChainSite S (k + 1)) 1 := by rfl

/-- Odd-sublattice controlled shift operator $(\hat U_\perp(2k+1))^{-\hat L(2k)}$ conditioned on
the left-neighbor even transverse necklace. -/
noncomputable def oddControlledShiftOp (S : ℕ) [NeZero S] (k : ZMod S) :
    NecklaceSpace S →ₗ[ℂ] NecklaceSpace S :=
  controlledShiftOp S (oddChainSite S (k + 1)) (evenChainSite S k) (-1)
theorem oddControlledShiftOp_def (S : ℕ) [NeZero S] (k : ZMod S) :
    oddControlledShiftOp S k =
      controlledShiftOp S (oddChainSite S (k + 1)) (evenChainSite S k) (-1) := by rfl

/-- Action of `evenControlledShiftOp S k` on single-spin-up kets replaces
`pos (evenChainSite S k)` with `pos (evenChainSite S k) + pos (oddChainSite S (k + 1))`. -/
@[simp] theorem evenControlledShiftOp_necklaceKet (S : ℕ) [NeZero S] (k : ZMod S)
    (pos : Fin (2 * S) → ZMod (2 * S + 1)) :
    evenControlledShiftOp S k (necklaceKet S pos) = necklaceKet S (Function.update pos
      (evenChainSite S k) (pos (evenChainSite S k) + pos (oddChainSite S (k + 1)))) := by
  simp [evenControlledShiftOp_def]

/-- Action of `oddControlledShiftOp S k` on single-spin-up kets replaces
`pos (oddChainSite S (k + 1))` with `pos (oddChainSite S (k + 1)) - pos (evenChainSite S k)`. -/
@[simp] theorem oddControlledShiftOp_necklaceKet (S : ℕ) [NeZero S] (k : ZMod S)
    (pos : Fin (2 * S) → ZMod (2 * S + 1)) :
    oddControlledShiftOp S k (necklaceKet S pos) = necklaceKet S (Function.update pos
      (oddChainSite S (k + 1)) (pos (oddChainSite S (k + 1)) - pos (evenChainSite S k))) := by
  rw [oddControlledShiftOp_def, controlledShiftOp_necklaceKet]; simp [sub_eq_add_neg]

/-- All even-sublattice controlled shift operators commute pairwise on `NecklaceSpace S`. -/
theorem commute_evenControlledShiftOp (S : ℕ) [NeZero S] (k₁ k₂ : ZMod S) :
    Commute (evenControlledShiftOp S k₁) (evenControlledShiftOp S k₂) :=
  commute_controlledShiftOp (oddChainSite_ne_evenChainSite S _ _).symm
    (oddChainSite_ne_evenChainSite S _ _).symm 1 1

/-- All odd-sublattice controlled shift operators commute pairwise on `NecklaceSpace S`. -/
theorem commute_oddControlledShiftOp (S : ℕ) [NeZero S] (k₁ k₂ : ZMod S) :
    Commute (oddControlledShiftOp S k₁) (oddControlledShiftOp S k₂) :=
  commute_controlledShiftOp (oddChainSite_ne_evenChainSite S _ _)
    (oddChainSite_ne_evenChainSite S _ _) (-1) (-1)

/-- Applying `evenControlledShiftOp 1 0` followed by `oddControlledShiftOp 1 0` fails to reproduce
the simultaneous update `(0, 2)` on `chiralNecklaceKet 1 (fun _ ↦ 1, fun _ ↦ 1)`. -/
theorem odd_mul_even_controlledShiftOp_one_ne :
    (oddControlledShiftOp 1 0 * evenControlledShiftOp 1 0)
        (chiralNecklaceKet 1 (fun _ ↦ (1 : ZMod 3), fun _ ↦ (1 : ZMod 3))) ≠
      chiralNecklaceKet 1 (fun _ ↦ (0 : ZMod 3), fun _ ↦ (2 : ZMod 3)) := by
  rw [mul_apply_eq_comp, chiralNecklaceKet_eq_necklaceKet, evenControlledShiftOp_necklaceKet,
    oddControlledShiftOp_necklaceKet, chiralNecklaceKet_eq_necklaceKet, ne_eq, necklaceKet_inj]
  intro h; have hodd := congr_fun h (oddChainSite 1 0)
  rw [Subsingleton.elim ((0 : ZMod 1) + 1) 0] at hodd
  simp [Function.update_of_ne (oddChainSite_ne_evenChainSite 1 0 0)] at hodd

/-- Applying `oddControlledShiftOp 1 0` followed by `evenControlledShiftOp 1 0` also fails to
reproduce the simultaneous update `(0, 2)` on `chiralNecklaceKet 1 (fun _ ↦ 1, fun _ ↦ 1)`. -/
theorem even_mul_odd_controlledShiftOp_one_ne :
    (evenControlledShiftOp 1 0 * oddControlledShiftOp 1 0)
        (chiralNecklaceKet 1 (fun _ ↦ (1 : ZMod 3), fun _ ↦ (1 : ZMod 3))) ≠
      chiralNecklaceKet 1 (fun _ ↦ (0 : ZMod 3), fun _ ↦ (2 : ZMod 3)) := by
  rw [mul_apply_eq_comp, chiralNecklaceKet_eq_necklaceKet, oddControlledShiftOp_necklaceKet,
    evenControlledShiftOp_necklaceKet, chiralNecklaceKet_eq_necklaceKet, ne_eq, necklaceKet_inj]
  intro h; have heven := congr_fun h (evenChainSite 1 0)
  rw [Subsingleton.elim ((0 : ZMod 1) + 1) 0] at heven
  have h12 : (1 : ZMod 3) = 2 := by
    simpa [Function.update_of_ne (oddChainSite_ne_evenChainSite 1 0 0).symm] using heven
  revert h12; decide

/-! ### Section 2: Inverted-Bracket Simultaneous Pairing and Scattering Operator -/

/-- Decomposition of torus spin configurations into even-sublattice (`evenChainSite S k`) and
odd-sublattice (`oddChainSite S k`) transverse necklace configurations. -/
def evenOddNecklaceEquiv (S : ℕ) [NeZero S] :
    (Fin (necklaceNumQubits S) → Bool) ≃
      ((ZMod S × ZMod (2 * S + 1) → Bool) × (ZMod S × ZMod (2 * S + 1) → Bool)) where
  toFun x := (fun kl ↦ x (necklaceSite S (evenChainSite S kl.1) kl.2),
    fun kl ↦ x (necklaceSite S (oddChainSite S kl.1) kl.2))
  invFun p q := let il := (necklaceSiteEquiv S).symm q
    if il.1.val % 2 = 0 then p.2 (((il.1.val / 2 : ℕ) : ZMod S), il.2)
    else p.1 (((il.1.val / 2 : ℕ) : ZMod S), il.2)
  left_inv x := by
    ext q; obtain ⟨i, l, rfl⟩ := exists_necklaceSite S q
    rcases eq_oddChainSite_or_evenChainSite S i with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · simp
    · simp [Nat.mul_add_div]
  right_inv p := by rcases p with ⟨xE, xO⟩; ext ⟨k, l⟩ <;> simp [Nat.mul_add_div]

@[simp, grind =] theorem evenOddNecklaceEquiv_fst_apply (S : ℕ) [NeZero S]
    (x : Fin (necklaceNumQubits S) → Bool) (k : ZMod S) (l : ZMod (2 * S + 1)) :
    (evenOddNecklaceEquiv S x).1 (k, l) = x (necklaceSite S (evenChainSite S k) l) := by rfl
@[simp, grind =] theorem evenOddNecklaceEquiv_snd_apply (S : ℕ) [NeZero S]
    (x : Fin (necklaceNumQubits S) → Bool) (k : ZMod S) (l : ZMod (2 * S + 1)) :
    (evenOddNecklaceEquiv S x).2 (k, l) = x (necklaceSite S (oddChainSite S k) l) := by rfl
@[simp, grind =] theorem evenOddNecklaceEquiv_symm_evenChainSite (S : ℕ) [NeZero S]
    (p : (ZMod S × ZMod (2 * S + 1) → Bool) × (ZMod S × ZMod (2 * S + 1) → Bool))
    (k : ZMod S) (l : ZMod (2 * S + 1)) :
    (evenOddNecklaceEquiv S).symm p (necklaceSite S (evenChainSite S k) l) = p.1 (k, l) := by
  simp [evenOddNecklaceEquiv, Nat.mul_add_div]
@[simp, grind =] theorem evenOddNecklaceEquiv_symm_oddChainSite (S : ℕ) [NeZero S]
    (p : (ZMod S × ZMod (2 * S + 1) → Bool) × (ZMod S × ZMod (2 * S + 1) → Bool))
    (k : ZMod S) (l : ZMod (2 * S + 1)) :
    (evenOddNecklaceEquiv S).symm p (necklaceSite S (oddChainSite S k) l) = p.2 (k, l) := by
  simp [evenOddNecklaceEquiv]

/-- Simultaneous inverted-bracket operator pairing $]\,U_{\mathrm{even}} ; U_{\mathrm{odd}}\,[$
combining the even-sublattice transition amplitude of `U_even` with the odd-sublattice transition
amplitude of `U_odd` on each initial ontological basis configuration. -/
noncomputable def invertedBracketOp (S : ℕ) [NeZero S]
    (U_even U_odd : NecklaceSpace S →ₗ[ℂ] NecklaceSpace S) :
    NecklaceSpace S →ₗ[ℂ] NecklaceSpace S :=
  matrixToQubitOp (Matrix.of fun y x ↦
    let xEO := evenOddNecklaceEquiv S x; let yEO := evenOddNecklaceEquiv S y
    (U_even (ket x)).ofLp ((evenOddNecklaceEquiv S).symm (yEO.1, xEO.2)) *
      (U_odd (ket x)).ofLp ((evenOddNecklaceEquiv S).symm (xEO.1, yEO.2)))
theorem invertedBracketOp_def (S : ℕ) [NeZero S]
    (U_even U_odd : NecklaceSpace S →ₗ[ℂ] NecklaceSpace S) :
    invertedBracketOp S U_even U_odd = matrixToQubitOp (Matrix.of fun y x ↦
      let xEO := evenOddNecklaceEquiv S x; let yEO := evenOddNecklaceEquiv S y
      (U_even (ket x)).ofLp ((evenOddNecklaceEquiv S).symm (yEO.1, xEO.2)) *
        (U_odd (ket x)).ofLp ((evenOddNecklaceEquiv S).symm (xEO.1, yEO.2))) := by rfl

/-- When `U_even` updates only the even sublattice to `yE` and `U_odd` updates only the odd
sublattice to `yO` on `ket x`, `invertedBracketOp S U_even U_odd` maps `ket x` deterministically
to `ket ((evenOddNecklaceEquiv S).symm (yE, yO))` without superpositions. -/
theorem invertedBracketOp_ket_of_even_odd (S : ℕ) [NeZero S]
    (U_even U_odd : NecklaceSpace S →ₗ[ℂ] NecklaceSpace S)
    (x : Fin (necklaceNumQubits S) → Bool) (yE yO : ZMod S × ZMod (2 * S + 1) → Bool)
    (hE : U_even (ket x) =
      ket ((evenOddNecklaceEquiv S).symm (yE, (evenOddNecklaceEquiv S x).2)))
    (hO : U_odd (ket x) =
      ket ((evenOddNecklaceEquiv S).symm ((evenOddNecklaceEquiv S x).1, yO))) :
    invertedBracketOp S U_even U_odd (ket x) = ket ((evenOddNecklaceEquiv S).symm (yE, yO)) := by
  ext y; rw [invertedBracketOp_def, matrixToQubitOp_ket]; dsimp only [Matrix.of_apply]
  rw [hE, hO]
  simp only [ket_apply, (evenOddNecklaceEquiv S).symm.injective.eq_iff,
    (evenOddNecklaceEquiv S).eq_symm_apply, Prod.ext_iff, and_true, true_and]
  by_cases h1 : (evenOddNecklaceEquiv S y).1 = yE <;>
    by_cases h2 : (evenOddNecklaceEquiv S y).2 = yO <;> simp [h1, h2]

/-- Local bond scattering operator $\hat{\mathcal{M}}(k)$ pairing `evenControlledShiftOp S k` and
`oddControlledShiftOp S k` via `invertedBracketOp`. -/
noncomputable def scatteringOp (S : ℕ) [NeZero S] (k : ZMod S) :
    NecklaceSpace S →ₗ[ℂ] NecklaceSpace S :=
  invertedBracketOp S (evenControlledShiftOp S k) (oddControlledShiftOp S k)
theorem scatteringOp_def (S : ℕ) [NeZero S] (k : ZMod S) :
    scatteringOp S k =
      invertedBracketOp S (evenControlledShiftOp S k) (oddControlledShiftOp S k) := by rfl

/-- Global scattering operator $\prod_{k=1}^S \hat{\mathcal{M}}(k)$ across all $S$
nearest-neighbor even--odd necklace pairs. -/
noncomputable def totalScatteringOp (S : ℕ) [NeZero S] :
    NecklaceSpace S →ₗ[ℂ] NecklaceSpace S :=
  (List.ofFn fun k : Fin S ↦ scatteringOp S (k.val : ZMod S)).prod
theorem totalScatteringOp_def (S : ℕ) [NeZero S] :
    totalScatteringOp S =
      (List.ofFn fun k : Fin S ↦ scatteringOp S (k.val : ZMod S)).prod := by rfl

private def sublatticePosVal (S : ℕ) (f : ZMod S × ZMod (2 * S + 1) → Bool) (k : ZMod S) : ℤ :=
  ∑ l : ZMod (2 * S + 1), if f (k, l) = false then l.valMinAbs else 0

private lemma transversePosVal_even_eq_sublatticePosVal (S : ℕ) [NeZero S] (k : ZMod S)
    (x : Fin (necklaceNumQubits S) → Bool) :
    transversePosVal S (evenChainSite S k) x =
      sublatticePosVal S (evenOddNecklaceEquiv S x).1 k := by
  rw [transversePosVal_def, sublatticePosVal]; rfl

private lemma transversePosVal_odd_eq_sublatticePosVal (S : ℕ) [NeZero S] (k : ZMod S)
    (x : Fin (necklaceNumQubits S) → Bool) :
    transversePosVal S (oddChainSite S k) x =
      sublatticePosVal S (evenOddNecklaceEquiv S x).2 k := by
  rw [transversePosVal_def, sublatticePosVal]; rfl

private def evenShiftSlice (S : ℕ) (k : ZMod S)
    (xO xE : ZMod S × ZMod (2 * S + 1) → Bool) : ZMod S × ZMod (2 * S + 1) → Bool :=
  fun ml ↦ if ml.1 = k then xE (k, ml.2 - (sublatticePosVal S xO (k + 1) : ZMod (2 * S + 1)))
    else xE ml

@[simp] private lemma evenShiftSlice_apply (S : ℕ) (k : ZMod S)
    (xO xE : ZMod S × ZMod (2 * S + 1) → Bool) (m : ZMod S) (l : ZMod (2 * S + 1)) :
    evenShiftSlice S k xO xE (m, l) =
      if m = k then xE (k, l - (sublatticePosVal S xO (k + 1) : ZMod (2 * S + 1)))
      else xE (m, l) := by rfl

private def oddShiftSlice (S : ℕ) (k : ZMod S)
    (xE xO : ZMod S × ZMod (2 * S + 1) → Bool) : ZMod S × ZMod (2 * S + 1) → Bool :=
  fun ml ↦ if ml.1 = k + 1 then xO (k + 1, ml.2 + (sublatticePosVal S xE k : ZMod (2 * S + 1)))
    else xO ml

@[simp] private lemma oddShiftSlice_apply (S : ℕ) (k : ZMod S)
    (xE xO : ZMod S × ZMod (2 * S + 1) → Bool) (m : ZMod S) (l : ZMod (2 * S + 1)) :
    oddShiftSlice S k xE xO (m, l) =
      if m = k + 1 then xO (k + 1, l + (sublatticePosVal S xE k : ZMod (2 * S + 1)))
      else xO (m, l) := by rfl

private lemma evenControlledShiftOp_ket_evenOdd (S : ℕ) [NeZero S] (k : ZMod S)
    (x : Fin (necklaceNumQubits S) → Bool) :
    evenControlledShiftOp S k (ket x) = ket ((evenOddNecklaceEquiv S).symm
      (evenShiftSlice S k (evenOddNecklaceEquiv S x).2 (evenOddNecklaceEquiv S x).1,
       (evenOddNecklaceEquiv S x).2)) := by
  rw [evenControlledShiftOp_def, controlledShiftOp_ket, one_mul,
    transversePosVal_odd_eq_sublatticePosVal, transverseShiftZPow_def, sitePermOp_ket]
  congr 1; ext q; obtain ⟨i, l, rfl⟩ := exists_necklaceSite S q
  rw [Function.comp_apply, ← Equiv.Perm.inv_def, ← zpow_neg]
  rcases eq_oddChainSite_or_evenChainSite S i with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [transverseShiftPerm_zpow_necklaceSite_ne (oddChainSite_ne_evenChainSite S m k),
      evenOddNecklaceEquiv_symm_oddChainSite, evenOddNecklaceEquiv_snd_apply]
  · rw [evenOddNecklaceEquiv_symm_evenChainSite]; dsimp only
    rw [evenShiftSlice_apply]; by_cases hm : m = k
    · subst hm; rw [transverseShiftPerm_zpow_necklaceSite_same]; simp [sub_eq_add_neg]
    · rw [transverseShiftPerm_zpow_necklaceSite_ne (evenChainSite_inj.not.mpr hm)]
      simp [hm]

private lemma oddControlledShiftOp_ket_evenOdd (S : ℕ) [NeZero S] (k : ZMod S)
    (x : Fin (necklaceNumQubits S) → Bool) :
    oddControlledShiftOp S k (ket x) = ket ((evenOddNecklaceEquiv S).symm
      ((evenOddNecklaceEquiv S x).1,
       oddShiftSlice S k (evenOddNecklaceEquiv S x).1 (evenOddNecklaceEquiv S x).2)) := by
  rw [oddControlledShiftOp_def, controlledShiftOp_ket, neg_one_mul,
    transversePosVal_even_eq_sublatticePosVal, transverseShiftZPow_def, sitePermOp_ket]
  congr 1; ext q; obtain ⟨i, l, rfl⟩ := exists_necklaceSite S q
  rw [Function.comp_apply, ← Equiv.Perm.inv_def, ← zpow_neg, neg_neg]
  rcases eq_oddChainSite_or_evenChainSite S i with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [evenOddNecklaceEquiv_symm_oddChainSite]; dsimp only
    rw [oddShiftSlice_apply]; by_cases hm : m = k + 1
    · subst hm; rw [transverseShiftPerm_zpow_necklaceSite_same]; simp
    · rw [transverseShiftPerm_zpow_necklaceSite_ne (oddChainSite_inj.not.mpr hm)]
      simp [hm]
  · rw [transverseShiftPerm_zpow_necklaceSite_ne (oddChainSite_ne_evenChainSite S (k + 1) m).symm,
      evenOddNecklaceEquiv_symm_evenChainSite, evenOddNecklaceEquiv_fst_apply]

private lemma scatteringOp_ket_evenOdd (S : ℕ) [NeZero S] (k : ZMod S)
    (x : Fin (necklaceNumQubits S) → Bool) :
    scatteringOp S k (ket x) = ket ((evenOddNecklaceEquiv S).symm
      (evenShiftSlice S k (evenOddNecklaceEquiv S x).2 (evenOddNecklaceEquiv S x).1,
       oddShiftSlice S k (evenOddNecklaceEquiv S x).1 (evenOddNecklaceEquiv S x).2)) :=
  invertedBracketOp_ket_of_even_odd S _ _ x _ _
    (evenControlledShiftOp_ket_evenOdd S k x) (oddControlledShiftOp_ket_evenOdd S k x)

/-- Action of `scatteringOp S k` on single-spin-up kets simultaneously updates `evenChainSite S k`
to `pos (evenChainSite S k) + pos (oddChainSite S (k + 1))` and `oddChainSite S (k + 1)` to
`pos (oddChainSite S (k + 1)) - pos (evenChainSite S k)`, fixing all other necklaces. -/
@[simp] theorem scatteringOp_necklaceKet (S : ℕ) [NeZero S] (k : ZMod S)
    (pos : Fin (2 * S) → ZMod (2 * S + 1)) :
    scatteringOp S k (necklaceKet S pos) = necklaceKet S (Function.update
      (Function.update pos (evenChainSite S k)
        (pos (evenChainSite S k) + pos (oddChainSite S (k + 1))))
      (oddChainSite S (k + 1)) (pos (oddChainSite S (k + 1)) - pos (evenChainSite S k))) := by
  rw [necklaceKet_def, scatteringOp_ket_evenOdd, necklaceKet_def]
  have hvalE : sublatticePosVal S (evenOddNecklaceEquiv S (encodeNecklace S pos)).1 k =
      (pos (evenChainSite S k)).valMinAbs := by
    rw [← transversePosVal_even_eq_sublatticePosVal, transversePosVal_encodeNecklace]
  have hvalO : sublatticePosVal S (evenOddNecklaceEquiv S (encodeNecklace S pos)).2 (k + 1) =
      (pos (oddChainSite S (k + 1))).valMinAbs := by
    rw [← transversePosVal_odd_eq_sublatticePosVal, transversePosVal_encodeNecklace]
  congr 1; ext q; obtain ⟨i, l, rfl⟩ := exists_necklaceSite S q
  rcases eq_oddChainSite_or_evenChainSite S i with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [evenOddNecklaceEquiv_symm_oddChainSite]; dsimp only
    rw [oddShiftSlice_apply, hvalE, ZMod.coe_valMinAbs]
    by_cases hm : m = k + 1
    · subst hm; simp [eq_sub_iff_add_eq]
    · simp [Function.update_of_ne (oddChainSite_ne_evenChainSite S m k), hm]
  · rw [evenOddNecklaceEquiv_symm_evenChainSite]; dsimp only
    rw [evenShiftSlice_apply, hvalO, ZMod.coe_valMinAbs, encodeNecklace_necklaceSite,
      Function.update_of_ne (oddChainSite_ne_evenChainSite S (k + 1) m).symm]
    by_cases hm : m = k
    · subst hm; simp [sub_eq_iff_eq_add]
    · simp [hm]

/-- Local bond scattering operators $\hat{\mathcal{M}}(k_1)$ and $\hat{\mathcal{M}}(k_2)$ commute
for all $k_1, k_2 \in \mathrm{ZMod}\,S$ on the entire torus Hilbert space `NecklaceSpace S`. -/
theorem commute_scatteringOp (S : ℕ) [NeZero S] (k₁ k₂ : ZMod S) :
    Commute (scatteringOp S k₁) (scatteringOp S k₂) := by
  by_cases hk : k₁ = k₂
  · subst hk; exact Commute.refl _
  · rw [Commute, SemiconjBy]; refine qubitOp_ext_ket fun x ↦ ?_
    have hk_add : k₁ + 1 ≠ k₂ + 1 := fun h ↦ hk (add_right_cancel h)
    have hvalE₁₂ : ∀ f g, sublatticePosVal S (evenShiftSlice S k₂ f g) k₁ =
        sublatticePosVal S g k₁ := fun f g ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [hk]
    have hvalE₂₁ : ∀ f g, sublatticePosVal S (evenShiftSlice S k₁ f g) k₂ =
        sublatticePosVal S g k₂ := fun f g ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [Ne.symm hk]
    have hvalO₁₂ : ∀ f g, sublatticePosVal S (oddShiftSlice S k₂ f g) (k₁ + 1) =
        sublatticePosVal S g (k₁ + 1) := fun f g ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [hk_add]
    have hvalO₂₁ : ∀ f g, sublatticePosVal S (oddShiftSlice S k₁ f g) (k₂ + 1) =
        sublatticePosVal S g (k₂ + 1) := fun f g ↦ Finset.sum_congr rfl fun _ _ ↦ by
      simp [Ne.symm hk_add]
    simp only [mul_apply_eq_comp, scatteringOp_ket_evenOdd, Equiv.apply_symm_apply]
    congr 2; ext ⟨m, l⟩
    · simp only [evenShiftSlice_apply, hvalO₁₂, hvalO₂₁]
      by_cases hm₁ : m = k₁
      · subst hm₁; simp [hk]
      · by_cases hm₂ : m = k₂
        · subst hm₂; simp [Ne.symm hk]
        · simp [hm₁, hm₂]
    · simp only [oddShiftSlice_apply, hvalE₁₂, hvalE₂₁]
      by_cases hm₁ : m = k₁ + 1
      · subst hm₁; simp [hk_add]
      · by_cases hm₂ : m = k₂ + 1
        · subst hm₂; simp [Ne.symm hk_add]
        · simp [hm₁, hm₂]

private lemma list_prod_evenControlledShiftOp_ket (S : ℕ) [NeZero S]
    {L : List (ZMod S)} (hL : L.Nodup) (x : Fin (necklaceNumQubits S) → Bool) :
    (L.map (evenControlledShiftOp S)).prod (ket x) = ket ((evenOddNecklaceEquiv S).symm
      (fun ml ↦ if ml.1 ∈ L then (evenOddNecklaceEquiv S x).1
          (ml.1, ml.2 - (sublatticePosVal S (evenOddNecklaceEquiv S x).2 (ml.1 + 1) :
            ZMod (2 * S + 1)))
        else (evenOddNecklaceEquiv S x).1 ml, (evenOddNecklaceEquiv S x).2)) := by
  induction L with
  | nil => simp
  | cons k ks ih =>
    rw [List.nodup_cons] at hL
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, ih hL.2,
      evenControlledShiftOp_ket_evenOdd, Equiv.apply_symm_apply]
    apply congr_arg ket; apply congr_arg (evenOddNecklaceEquiv S).symm
    refine Prod.ext (funext fun ⟨m, l⟩ ↦ ?_) rfl
    dsimp only; rw [evenShiftSlice_apply]
    by_cases hm : m = k
    · subst hm; simp [hL.1]
    · simp [hm]

private lemma list_prod_oddControlledShiftOp_ket (S : ℕ) [NeZero S]
    {L : List (ZMod S)} (hL : L.Nodup) (x : Fin (necklaceNumQubits S) → Bool) :
    (L.map (oddControlledShiftOp S)).prod (ket x) = ket ((evenOddNecklaceEquiv S).symm
      ((evenOddNecklaceEquiv S x).1, fun ml ↦ if ml.1 - 1 ∈ L then (evenOddNecklaceEquiv S x).2
          (ml.1, ml.2 + (sublatticePosVal S (evenOddNecklaceEquiv S x).1 (ml.1 - 1) :
            ZMod (2 * S + 1)))
        else (evenOddNecklaceEquiv S x).2 ml)) := by
  induction L with
  | nil => simp
  | cons k ks ih =>
    rw [List.nodup_cons] at hL
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, ih hL.2,
      oddControlledShiftOp_ket_evenOdd, Equiv.apply_symm_apply]
    apply congr_arg ket; apply congr_arg (evenOddNecklaceEquiv S).symm
    refine Prod.ext rfl (funext fun ⟨m, l⟩ ↦ ?_)
    dsimp only; rw [oddShiftSlice_apply]
    by_cases hm : m = k + 1
    · subst hm; simp [add_sub_cancel_right, hL.1]
    · have hm' : m - 1 ≠ k := fun h ↦ hm (eq_add_of_sub_eq h)
      simp [hm, hm']

private lemma list_prod_scatteringOp_ket (S : ℕ) [NeZero S]
    {L : List (ZMod S)} (hL : L.Nodup) (x : Fin (necklaceNumQubits S) → Bool) :
    (L.map (scatteringOp S)).prod (ket x) = ket ((evenOddNecklaceEquiv S).symm
      (fun ml ↦ if ml.1 ∈ L then (evenOddNecklaceEquiv S x).1
          (ml.1, ml.2 - (sublatticePosVal S (evenOddNecklaceEquiv S x).2 (ml.1 + 1) :
            ZMod (2 * S + 1)))
        else (evenOddNecklaceEquiv S x).1 ml,
       fun ml ↦ if ml.1 - 1 ∈ L then (evenOddNecklaceEquiv S x).2
          (ml.1, ml.2 + (sublatticePosVal S (evenOddNecklaceEquiv S x).1 (ml.1 - 1) :
            ZMod (2 * S + 1)))
        else (evenOddNecklaceEquiv S x).2 ml)) := by
  induction L with
  | nil => simp
  | cons k ks ih =>
    rw [List.nodup_cons] at hL
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, ih hL.2,
      scatteringOp_ket_evenOdd, Equiv.apply_symm_apply]
    have hvalO : sublatticePosVal S (fun ml : ZMod S × ZMod (2 * S + 1) ↦ if ml.1 - 1 ∈ ks then
          (evenOddNecklaceEquiv S x).2 (ml.1, ml.2 +
            (sublatticePosVal S (evenOddNecklaceEquiv S x).1 (ml.1 - 1) : ZMod (2 * S + 1)))
        else (evenOddNecklaceEquiv S x).2 ml) (k + 1) =
        sublatticePosVal S (evenOddNecklaceEquiv S x).2 (k + 1) :=
      Finset.sum_congr rfl fun _ _ ↦ by simp [add_sub_cancel_right, hL.1]
    have hvalE : sublatticePosVal S (fun ml : ZMod S × ZMod (2 * S + 1) ↦ if ml.1 ∈ ks then
          (evenOddNecklaceEquiv S x).1 (ml.1, ml.2 -
            (sublatticePosVal S (evenOddNecklaceEquiv S x).2 (ml.1 + 1) : ZMod (2 * S + 1)))
        else (evenOddNecklaceEquiv S x).1 ml) k =
        sublatticePosVal S (evenOddNecklaceEquiv S x).1 k :=
      Finset.sum_congr rfl fun _ _ ↦ by simp [hL.1]
    apply congr_arg ket; apply congr_arg (evenOddNecklaceEquiv S).symm
    refine Prod.ext (funext fun ⟨m, l⟩ ↦ ?_) (funext fun ⟨m, l⟩ ↦ ?_)
    · dsimp only; rw [evenShiftSlice_apply, hvalO]
      by_cases hm : m = k
      · subst hm; simp [hL.1]
      · simp [hm]
    · dsimp only; rw [oddShiftSlice_apply, hvalE]
      by_cases hm : m = k + 1
      · subst hm; simp [add_sub_cancel_right, hL.1]
      · have hm' : m - 1 ≠ k := fun h ↦ hm (eq_add_of_sub_eq h)
        simp [hm, hm']

private lemma nodup_ofFn_zmod (S : ℕ) :
    (List.ofFn fun k : Fin S ↦ (k.val : ZMod S)).Nodup :=
  List.nodup_ofFn.mpr fun k₁ k₂ h ↦ Fin.ext <| by
    simpa [ZMod.val_natCast_of_lt k₁.isLt, ZMod.val_natCast_of_lt k₂.isLt] using
      congr_arg ZMod.val h

private lemma mem_ofFn_zmod (S : ℕ) [NeZero S] (m : ZMod S) :
    m ∈ List.ofFn fun k : Fin S ↦ (k.val : ZMod S) :=
  List.mem_ofFn.mpr ⟨⟨m.val, m.val_lt⟩, ZMod.natCast_zmod_val m⟩

/-- Global inverted-bracket factorization of $\prod_{k=1}^S \hat{\mathcal{M}}(k)$ into the product
of all even-sublattice controlled shifts paired with the product of all odd-sublattice controlled
shifts. -/
theorem totalScatteringOp_eq_invertedBracketOp (S : ℕ) [NeZero S] :
    totalScatteringOp S = invertedBracketOp S
      (List.ofFn fun k : Fin S ↦ evenControlledShiftOp S (k.val : ZMod S)).prod
      (List.ofFn fun k : Fin S ↦ oddControlledShiftOp S (k.val : ZMod S)).prod := by
  refine qubitOp_ext_ket fun x ↦ ?_
  let L : List (ZMod S) := List.ofFn fun k : Fin S ↦ (k.val : ZMod S)
  have hmap_sc : (List.ofFn fun k : Fin S ↦ scatteringOp S (k.val : ZMod S)) =
      L.map (scatteringOp S) := by rw [List.map_ofFn]; rfl
  have hmap_ev : (List.ofFn fun k : Fin S ↦ evenControlledShiftOp S (k.val : ZMod S)) =
      L.map (evenControlledShiftOp S) := by rw [List.map_ofFn]; rfl
  have hmap_od : (List.ofFn fun k : Fin S ↦ oddControlledShiftOp S (k.val : ZMod S)) =
      L.map (oddControlledShiftOp S) := by rw [List.map_ofFn]; rfl
  rw [totalScatteringOp_def, hmap_sc, hmap_ev, hmap_od,
    list_prod_scatteringOp_ket S (nodup_ofFn_zmod S) x,
    invertedBracketOp_ket_of_even_odd S _ _ x _ _
      (list_prod_evenControlledShiftOp_ket S (nodup_ofFn_zmod S) x)
      (list_prod_oddControlledShiftOp_ket S (nodup_ofFn_zmod S) x)]

/-- Action of `totalScatteringOp S` on a chiral single-spin-up state `chiralNecklaceKet S p`
produces the intermediate scattered state with odd profile `fun k ↦ p.1 k - p.2 (k - 1)` and even
profile `fun k ↦ p.2 k + p.1 (k + 1)`. -/
@[simp] theorem totalScatteringOp_chiralNecklaceKet (S : ℕ) [NeZero S]
    (p : (ZMod S → ZMod (2 * S + 1)) × (ZMod S → ZMod (2 * S + 1))) :
    totalScatteringOp S (chiralNecklaceKet S p) =
      chiralNecklaceKet S (fun k ↦ p.1 k - p.2 (k - 1), fun k ↦ p.2 k + p.1 (k + 1)) := by
  let L : List (ZMod S) := List.ofFn fun k : Fin S ↦ (k.val : ZMod S)
  have hmap_sc : (List.ofFn fun k : Fin S ↦ scatteringOp S (k.val : ZMod S)) =
      L.map (scatteringOp S) := by rw [List.map_ofFn]; rfl
  rw [totalScatteringOp_def, hmap_sc, chiralNecklaceKet_def,
    list_prod_scatteringOp_ket S (nodup_ofFn_zmod S), chiralNecklaceKet_def]
  have hvalO (m : ZMod S) :
      sublatticePosVal S (evenOddNecklaceEquiv S (encodeChiralNecklace S p)).2 m =
        (p.1 m).valMinAbs := by
    rw [← transversePosVal_odd_eq_sublatticePosVal, encodeChiralNecklace_def,
      transversePosVal_encodeNecklace, chiralNecklacePos_oddChainSite]
  have hvalE (m : ZMod S) :
      sublatticePosVal S (evenOddNecklaceEquiv S (encodeChiralNecklace S p)).1 m =
        (p.2 m).valMinAbs := by
    rw [← transversePosVal_even_eq_sublatticePosVal, encodeChiralNecklace_def,
      transversePosVal_encodeNecklace, chiralNecklacePos_evenChainSite]
  congr 1; ext q; obtain ⟨i, l, rfl⟩ := exists_necklaceSite S q
  rcases eq_oddChainSite_or_evenChainSite S i with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : m - 1 ∈ L := mem_ofFn_zmod S (m - 1)
    rw [evenOddNecklaceEquiv_symm_oddChainSite]; dsimp only
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h, hvalE, ZMod.coe_valMinAbs,
      evenOddNecklaceEquiv_snd_apply, encodeChiralNecklace_oddChainSite,
      encodeChiralNecklace_oddChainSite]
    simp [eq_sub_iff_add_eq]
  · have hm : m ∈ L := mem_ofFn_zmod S m
    rw [evenOddNecklaceEquiv_symm_evenChainSite]; dsimp only
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h, hvalO, ZMod.coe_valMinAbs,
      evenOddNecklaceEquiv_fst_apply, encodeChiralNecklace_evenChainSite,
      encodeChiralNecklace_evenChainSite]
    simp [sub_eq_iff_eq_add, add_comm]

/-! ### Section 3: Exponential Hamiltonian Representation of the Scattering Operator -/

private lemma matrix_ext_mulVec_ket {n : ℕ}
    {M₁ M₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (h : ∀ x : Fin n → Bool, M₁ *ᵥ (ket x).ofLp = M₂ *ᵥ (ket x).ofLp) : M₁ = M₂ := by
  rw [← qubitOpMatrix_matrixToQubitOp M₁, ← qubitOpMatrix_matrixToQubitOp M₂]
  exact congr_arg _ (qubitOp_ext_ket fun x ↦ matrixToQubitOp_eq_of_mulVec_eq (h x))

/-- Matrix exponential identity for a single controlled transverse shift operator when target `i`
and control `j` are distinct longitudinal sites and $T \ne 0$. -/
theorem qubitOpMatrix_controlledShiftOp_eq_exp {S : ℕ} {i j : Fin (2 * S)} (hij : i ≠ j)
    {T : ℝ} (hT : T ≠ 0) (sgn : ℤ) :
    qubitOpMatrix (controlledShiftOp S i j sgn) =
      NormedSpace.exp ((-(sgn : ℂ) * (Complex.I * (T : ℂ))) •
        (transverseHamiltonian S T i * qubitOpMatrix (transversePosOp S j))) := by
  refine matrix_ext_mulVec_ket fun x ↦ ?_
  rw [← Matrix.smul_mul, exp_mul_mulVec_of_commute
    ((commute_transverseHamiltonian_transversePosOp T hij).smul_left _)
    (qubitOpMatrix_transversePosOp_mulVec_ket S j x)]
  have hsmul : (transversePosVal S j x : ℂ) •
      ((-(sgn : ℂ) * (Complex.I * (T : ℂ))) • transverseHamiltonian S T i) =
      (sgn * transversePosVal S j x) •
        (-(Complex.I * (T : ℂ)) • transverseHamiltonian S T i) := by
    rw [← Int.cast_smul_eq_zsmul ℂ, smul_smul, smul_smul, Int.cast_mul]; congr 1; ring
  rw [hsmul, exp_zsmul_neg_I_smul_transverseHamiltonian S hT i _,
    qubitOpMatrix_mulVec, qubitOpMatrix_mulVec, controlledShiftOp_ket]

private lemma exp_list_sum_of_commute {m : Type*} [Fintype m] [DecidableEq m]
    {L : List (Matrix m m ℂ)} (hcomm : ∀ A ∈ L, ∀ B ∈ L, Commute A B) :
    NormedSpace.exp L.sum = (L.map NormedSpace.exp).prod := by
  induction L with
  | nil => simp [NormedSpace.exp_zero]
  | cons A As ih =>
    have hA_As : Commute A As.sum :=
      Commute.list_sum_right A As fun B hB ↦
        hcomm A List.mem_cons_self B (List.mem_cons_of_mem A hB)
    rw [List.sum_cons, List.map_cons, List.prod_cons, Matrix.exp_add_of_commute A As.sum hA_As,
      ih fun B₁ h₁ B₂ h₂ ↦ hcomm B₁ (List.mem_cons_of_mem A h₁) B₂ (List.mem_cons_of_mem A h₂)]

private lemma exp_fin_sum_of_commute {m : Type*} [Fintype m] [DecidableEq m] {S : ℕ}
    (f : Fin S → Matrix m m ℂ) (hcomm : ∀ k₁ k₂ : Fin S, Commute (f k₁) (f k₂)) :
    NormedSpace.exp (∑ k : Fin S, f k) =
      (List.ofFn fun k : Fin S ↦ NormedSpace.exp (f k)).prod := by
  rw [← Fin.sum_ofFn, exp_list_sum_of_commute, List.map_ofFn]
  · rfl
  · simp only [List.mem_ofFn]; rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩; exact hcomm k₁ k₂

private lemma commute_mul_mul {R : Type*} [Semiring R] {a b c d : R}
    (hac : Commute a c) (had : Commute a d) (hbc : Commute b c) (hbd : Commute b d) :
    Commute (a * b) (c * d) :=
  (hac.mul_right had).mul_left (hbc.mul_right hbd)

/-- Matrix exponential representation of the product of all even-sublattice controlled shift
operators for $T \ne 0$. -/
theorem qubitOpMatrix_evenControlledShiftOp_prod_eq_exp (S : ℕ) [NeZero S] {T : ℝ} (hT : T ≠ 0) :
    qubitOpMatrix
        ((List.ofFn fun k : Fin S ↦ evenControlledShiftOp S (k.val : ZMod S)).prod) =
      NormedSpace.exp (-(Complex.I * (T : ℂ)) • ∑ k : Fin S,
        transverseHamiltonian S T (evenChainSite S (k.val : ZMod S)) *
          qubitOpMatrix (transversePosOp S (oddChainSite S ((k.val : ZMod S) + 1)))) := by
  rw [Finset.smul_sum, exp_fin_sum_of_commute]
  · rw [qubitOpMatrix_list_prod_aux, List.map_ofFn]
    refine congr_arg List.prod (congr_arg List.ofFn (funext fun k ↦ ?_))
    dsimp only [Function.comp_apply]
    rw [evenControlledShiftOp_def,
      qubitOpMatrix_controlledShiftOp_eq_exp (oddChainSite_ne_evenChainSite S _ _).symm hT 1]
    simp
  · intro k₁ k₂
    exact (commute_mul_mul (commute_transverseHamiltonian S T _ _)
      (commute_transverseHamiltonian_transversePosOp T (oddChainSite_ne_evenChainSite S _ _).symm)
      (commute_transverseHamiltonian_transversePosOp T
        (oddChainSite_ne_evenChainSite S _ _).symm).symm
      (commute_qubitOpMatrix_iff.mpr (commute_transversePosOp S _ _))).smul_left _ |>.smul_right _

/-- Matrix exponential representation of the product of all odd-sublattice controlled shift
operators for $T \ne 0$. -/
theorem qubitOpMatrix_oddControlledShiftOp_prod_eq_exp (S : ℕ) [NeZero S] {T : ℝ} (hT : T ≠ 0) :
    qubitOpMatrix
        ((List.ofFn fun k : Fin S ↦ oddControlledShiftOp S (k.val : ZMod S)).prod) =
      NormedSpace.exp ((Complex.I * (T : ℂ)) • ∑ k : Fin S,
        transverseHamiltonian S T (oddChainSite S ((k.val : ZMod S) + 1)) *
          qubitOpMatrix (transversePosOp S (evenChainSite S (k.val : ZMod S)))) := by
  rw [Finset.smul_sum, exp_fin_sum_of_commute]
  · rw [qubitOpMatrix_list_prod_aux, List.map_ofFn]
    refine congr_arg List.prod (congr_arg List.ofFn (funext fun k ↦ ?_))
    dsimp only [Function.comp_apply]
    rw [oddControlledShiftOp_def,
      qubitOpMatrix_controlledShiftOp_eq_exp (oddChainSite_ne_evenChainSite S _ _) hT (-1)]
    simp
  · intro k₁ k₂
    exact (commute_mul_mul (commute_transverseHamiltonian S T _ _)
      (commute_transverseHamiltonian_transversePosOp T (oddChainSite_ne_evenChainSite S _ _))
      (commute_transverseHamiltonian_transversePosOp T (oddChainSite_ne_evenChainSite S _ _)).symm
      (commute_qubitOpMatrix_iff.mpr (commute_transversePosOp S _ _))).smul_left _ |>.smul_right _

/-- Exact inverted-bracket exponential Hamiltonian representation of `totalScatteringOp S` on the
entire Hilbert space `NecklaceSpace S` for all $T \ne 0$. -/
theorem totalScatteringOp_eq_invertedBracketOp_exp (S : ℕ) [NeZero S] {T : ℝ} (hT : T ≠ 0) :
    totalScatteringOp S = invertedBracketOp S
      (matrixToQubitOp (NormedSpace.exp (-(Complex.I * (T : ℂ)) • ∑ k : Fin S,
        transverseHamiltonian S T (evenChainSite S (k.val : ZMod S)) *
          qubitOpMatrix (transversePosOp S (oddChainSite S ((k.val : ZMod S) + 1))))))
      (matrixToQubitOp (NormedSpace.exp ((Complex.I * (T : ℂ)) • ∑ k : Fin S,
        transverseHamiltonian S T (oddChainSite S ((k.val : ZMod S) + 1)) *
          qubitOpMatrix (transversePosOp S (evenChainSite S (k.val : ZMod S)))))) := by
  rw [← qubitOpMatrix_evenControlledShiftOp_prod_eq_exp S hT,
    ← qubitOpMatrix_oddControlledShiftOp_prod_eq_exp S hT,
    matrixToQubitOp_qubitOpMatrix, matrixToQubitOp_qubitOpMatrix,
    ← totalScatteringOp_eq_invertedBracketOp S]

/-! ### Section 4: Kinetic Evolution, Hamiltonian, and Main Dirac Automaton Theorem -/

private def longitudinalLiftPerm (S : ℕ) (σ : Equiv.Perm (Fin (2 * S))) :
    Equiv.Perm (Fin (necklaceNumQubits S)) :=
  (necklaceSiteEquiv S).symm.trans
    ((Equiv.prodCongr σ (Equiv.refl (ZMod (2 * S + 1)))).trans (necklaceSiteEquiv S))

@[simp] private lemma longitudinalLiftPerm_necklaceSite (S : ℕ) (σ : Equiv.Perm (Fin (2 * S)))
    (i : Fin (2 * S)) (l : ZMod (2 * S + 1)) :
    longitudinalLiftPerm S σ (necklaceSite S i l) = necklaceSite S (σ i) l := by
  simp [longitudinalLiftPerm, necklaceSite_def]

private lemma longitudinalLiftPerm_symm (S : ℕ) (σ : Equiv.Perm (Fin (2 * S))) :
    (longitudinalLiftPerm S σ).symm = longitudinalLiftPerm S σ.symm :=
  Equiv.ext fun q ↦ by
    obtain ⟨i, l, rfl⟩ := exists_necklaceSite S q
    exact (longitudinalLiftPerm S σ).symm_apply_eq.mpr (by simp)

/-- Torus site permutation implementing one-step chiral longitudinal kinematics across all
transverse necklaces simultaneously. -/
def kineticPerm (S : ℕ) [NeZero S] : Equiv.Perm (Fin (necklaceNumQubits S)) :=
  longitudinalLiftPerm S (oddBondPerm S * evenBondPerm S)
theorem kineticPerm_def (S : ℕ) [NeZero S] :
    kineticPerm S = (necklaceSiteEquiv S).symm.trans
      ((Equiv.prodCongr (oddBondPerm S * evenBondPerm S) (Equiv.refl (ZMod (2 * S + 1)))).trans
        (necklaceSiteEquiv S)) := by rfl

@[simp, grind =] theorem kineticPerm_necklaceSite_odd (S : ℕ) [NeZero S] (k : ZMod S)
    (l : ZMod (2 * S + 1)) :
    kineticPerm S (necklaceSite S (oddChainSite S k) l) =
      necklaceSite S (oddChainSite S (k - 1)) l := by simp [kineticPerm]

@[simp, grind =] theorem kineticPerm_necklaceSite_even (S : ℕ) [NeZero S] (k : ZMod S)
    (l : ZMod (2 * S + 1)) :
    kineticPerm S (necklaceSite S (evenChainSite S k) l) =
      necklaceSite S (evenChainSite S (k + 1)) l := by simp [kineticPerm]

/-- Exact $S$-step periodicity `(kineticPerm S) ^ S = 1`. -/
@[simp] theorem kineticPerm_pow_self (S : ℕ) [NeZero S] : (kineticPerm S) ^ S = 1 := by
  have hodd : ∀ (m : ℕ) (k : ZMod S) (l : ZMod (2 * S + 1)),
      ((kineticPerm S) ^ m) (necklaceSite S (oddChainSite S k) l) =
        necklaceSite S (oddChainSite S (k - m)) l := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => intro k l; rw [pow_succ', Equiv.Perm.mul_apply, ih,
        kineticPerm_necklaceSite_odd, Nat.cast_add, Nat.cast_one, sub_sub]
  have heven : ∀ (m : ℕ) (k : ZMod S) (l : ZMod (2 * S + 1)),
      ((kineticPerm S) ^ m) (necklaceSite S (evenChainSite S k) l) =
        necklaceSite S (evenChainSite S (k + m)) l := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => intro k l; rw [pow_succ', Equiv.Perm.mul_apply, ih,
        kineticPerm_necklaceSite_even, Nat.cast_add, Nat.cast_one, add_assoc]
  refine Equiv.ext fun q ↦ ?_
  obtain ⟨i, l, rfl⟩ := exists_necklaceSite S q
  rcases eq_oddChainSite_or_evenChainSite S i with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [hodd, ZMod.natCast_self, sub_zero, Equiv.Perm.one_apply]
  · rw [heven, ZMod.natCast_self, add_zero, Equiv.Perm.one_apply]

/-- Unitary kinetic evolution operator $\hat U_{\mathrm{kin}}$ transporting complete transverse
necklaces left on odd sites and right on even sites. -/
def kineticEvolutionOp (S : ℕ) [NeZero S] : NecklaceSpace S →ₗ[ℂ] NecklaceSpace S :=
  sitePermOp (kineticPerm S)
theorem kineticEvolutionOp_def (S : ℕ) [NeZero S] :
    kineticEvolutionOp S = sitePermOp (kineticPerm S) := by rfl

private lemma list_prod_swap_fix_aux {α ι : Type*} [DecidableEq α] {L : List ι} {a b : ι → α}
    {x : α} (hxa : ∀ m ∈ L, x ≠ a m) (hxb : ∀ m ∈ L, x ≠ b m) :
    (L.map fun m ↦ Equiv.swap (a m) (b m)).prod x = x := by
  induction L with
  | nil => rfl
  | cons p s ih =>
    rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply,
      ih (fun m hm ↦ hxa m (List.mem_cons_of_mem p hm))
        (fun m hm ↦ hxb m (List.mem_cons_of_mem p hm)),
      Equiv.swap_apply_of_ne_of_ne (hxa p List.mem_cons_self) (hxb p List.mem_cons_self)]

private lemma list_prod_disjoint_swap_apply_left {α ι : Type*} [DecidableEq α] {L : List ι}
    (hL : L.Nodup) {a b : ι → α} (ha : Function.Injective a) (hb : Function.Injective b)
    (hab : ∀ k k', a k ≠ b k') {k : ι} (hk : k ∈ L) :
    (L.map fun m ↦ Equiv.swap (a m) (b m)).prod (a k) = b k := by
  induction L with
  | nil => cases hk
  | cons p s ih =>
    rw [List.nodup_cons] at hL; rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]
    rcases List.mem_cons.mp hk with rfl | hks
    · rw [list_prod_swap_fix_aux (fun m hm h ↦ hL.1 (by rwa [ha h])) (fun m _ ↦ hab k m),
        Equiv.swap_apply_left]
    · rw [ih hL.2 hks, Equiv.swap_apply_of_ne_of_ne (hab p k).symm
        (fun h ↦ hL.1 (by rwa [← hb h]))]

private def sliceCoordPerm (S : ℕ) (σ : Equiv.Perm (Fin (2 * S))) (l : ZMod (2 * S + 1)) :
    Equiv.Perm (Fin (2 * S) × ZMod (2 * S + 1)) where
  toFun p := (if p.2 = l then σ p.1 else p.1, p.2)
  invFun p := (if p.2 = l then σ.symm p.1 else p.1, p.2)
  left_inv := fun ⟨_, l'⟩ ↦ by by_cases hl : l' = l <;> simp [hl]
  right_inv := fun ⟨_, l'⟩ ↦ by by_cases hl : l' = l <;> simp [hl]

private def sliceBondPerm (S : ℕ) (σ : Equiv.Perm (Fin (2 * S))) (l : ZMod (2 * S + 1)) :
    Equiv.Perm (Fin (necklaceNumQubits S)) :=
  (necklaceSiteEquiv S).symm.trans ((sliceCoordPerm S σ l).trans (necklaceSiteEquiv S))

private lemma sliceBondPerm_same (S : ℕ) (σ : Equiv.Perm (Fin (2 * S))) (i : Fin (2 * S))
    (l : ZMod (2 * S + 1)) :
    sliceBondPerm S σ l (necklaceSite S i l) = necklaceSite S (σ i) l := by
  simp [sliceBondPerm, sliceCoordPerm, necklaceSite_def]

private lemma sliceBondPerm_ne (S : ℕ) (σ : Equiv.Perm (Fin (2 * S))) (i : Fin (2 * S))
    {l l' : ZMod (2 * S + 1)} (hne : l' ≠ l) :
    sliceBondPerm S σ l (necklaceSite S i l') = necklaceSite S i l' := by
  simp [sliceBondPerm, sliceCoordPerm, necklaceSite_def, hne]

private lemma sliceBondPerm_eq_prod_swaps (S : ℕ) [NeZero S] (σ : Equiv.Perm (Fin (2 * S)))
    (l : ZMod (2 * S + 1)) (a b : ZMod S → Fin (2 * S))
    (ha : Function.Injective a) (hb : Function.Injective b) (hab : ∀ z z', a z ≠ b z')
    (hσa : ∀ z, σ (a z) = b z) (hσb : ∀ z, σ (b z) = a z)
    (hsurj : ∀ i, (∃ z, i = a z) ∨ (∃ z, i = b z)) :
    sliceBondPerm S σ l = (List.ofFn fun k : Fin S ↦
      Equiv.swap (necklaceSite S (a (k.val : ZMod S)) l)
        (necklaceSite S (b (k.val : ZMod S)) l)).prod := by
  let L := List.ofFn fun k : Fin S ↦ (k.val : ZMod S)
  have ha' : Function.Injective (fun z : ZMod S ↦ necklaceSite S (a z) l) :=
    fun _ _ h ↦ ha (necklaceSite_inj.mp h).1
  have hb' : Function.Injective (fun z : ZMod S ↦ necklaceSite S (b z) l) :=
    fun _ _ h ↦ hb (necklaceSite_inj.mp h).1
  have hab' : ∀ z z', necklaceSite S (a z) l ≠ necklaceSite S (b z') l :=
    fun z z' h ↦ hab z z' (necklaceSite_inj.mp h).1
  have hmap : (List.ofFn fun k : Fin S ↦
      Equiv.swap (necklaceSite S (a (k.val : ZMod S)) l)
        (necklaceSite S (b (k.val : ZMod S)) l)) =
      L.map (fun z ↦ Equiv.swap (necklaceSite S (a z) l) (necklaceSite S (b z) l)) := by
    rw [List.map_ofFn]; rfl
  rw [hmap]; refine Equiv.ext fun q ↦ ?_
  obtain ⟨i, l', rfl⟩ := exists_necklaceSite S q
  by_cases hl : l' = l
  · subst hl; rcases hsurj i with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · rw [sliceBondPerm_same, hσa,
        list_prod_disjoint_swap_apply_left (nodup_ofFn_zmod S) ha' hb' hab' (mem_ofFn_zmod S z)]
    · have hswap :
          (L.map fun m ↦ Equiv.swap (necklaceSite S (a m) l') (necklaceSite S (b m) l')) =
          (L.map fun m ↦ Equiv.swap (necklaceSite S (b m) l') (necklaceSite S (a m) l')) :=
        List.map_congr_left fun _ _ ↦ Equiv.swap_comm _ _
      rw [sliceBondPerm_same, hσb, hswap,
        list_prod_disjoint_swap_apply_left (nodup_ofFn_zmod S) hb' ha'
          (fun _ _ ↦ (hab' _ _).symm) (mem_ofFn_zmod S z)]
  · rw [sliceBondPerm_ne S σ i hl,
      list_prod_swap_fix_aux (fun z _ h ↦ hl (necklaceSite_inj.mp h).2)
        (fun z _ h ↦ hl (necklaceSite_inj.mp h).2)]

private lemma list_prod_sliceBondPerm_apply_not_mem (S : ℕ)
    (σ : Equiv.Perm (Fin (2 * S))) {L : List (ZMod (2 * S + 1))}
    {l' : ZMod (2 * S + 1)} (hl' : l' ∉ L) (i : Fin (2 * S)) :
    (L.map (sliceBondPerm S σ)).prod (necklaceSite S i l') = necklaceSite S i l' := by
  induction L with
  | nil => rfl
  | cons l ls ih =>
    rw [List.mem_cons, not_or] at hl'
    rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, ih hl'.2,
      sliceBondPerm_ne S σ i hl'.1]

private lemma list_prod_sliceBondPerm_apply_mem (S : ℕ)
    (σ : Equiv.Perm (Fin (2 * S))) {L : List (ZMod (2 * S + 1))} (hL : L.Nodup)
    {l' : ZMod (2 * S + 1)} (hl' : l' ∈ L) (i : Fin (2 * S)) :
    (L.map (sliceBondPerm S σ)).prod (necklaceSite S i l') = necklaceSite S (σ i) l' := by
  induction L with
  | nil => cases hl'
  | cons l ls ih =>
    rw [List.nodup_cons] at hL; rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]
    rcases List.mem_cons.mp hl' with rfl | hmem
    · rw [list_prod_sliceBondPerm_apply_not_mem S σ hL.1 i, sliceBondPerm_same]
    · rw [ih hL.2 hmem, sliceBondPerm_ne S σ (σ i) (fun h ↦ hL.1 (by rwa [← h]))]

/-- Factorization of `kineticEvolutionOp S` as the product over transverse coordinates
$l = -S, \dots, S$ of nearest-neighbor odd-bond and even-bond spin-exchange operators
$\hat P_{2k-1,2k;l}$ and $\hat P_{2k',2k'+1;l}$. -/
theorem kineticEvolutionOp_eq_prod_spinExchangeOp (S : ℕ) [NeZero S] :
    kineticEvolutionOp S =
      (List.ofFn fun m : Fin (2 * S + 1) ↦
        let l : ZMod (2 * S + 1) := (-(S : ℤ) + m.val : ℤ)
        (List.ofFn fun k : Fin S ↦
          spinExchangeOp (necklaceSite S (oddChainSite S (k.val : ZMod S)) l)
            (necklaceSite S (evenChainSite S (k.val : ZMod S)) l)).prod *
        (List.ofFn fun k' : Fin S ↦
          spinExchangeOp (necklaceSite S (evenChainSite S (k'.val : ZMod S)) l)
            (necklaceSite S (oddChainSite S ((k'.val : ZMod S) + 1)) l)).prod).prod := by
  let f : Fin (2 * S + 1) → ZMod (2 * S + 1) :=
    fun m ↦ ((-(S : ℤ) + m.val : ℤ) : ZMod (2 * S + 1))
  have hf_inj : Function.Injective f := fun m₁ m₂ h ↦ by
    simp only [f, Int.cast_add, Int.cast_neg, Int.cast_natCast, add_right_inj] at h
    exact Fin.ext (by
      simpa [ZMod.val_natCast_of_lt m₁.isLt, ZMod.val_natCast_of_lt m₂.isLt] using
        congr_arg ZMod.val h)
  have hf_surj : Function.Surjective f := (Finite.injective_iff_bijective.mp hf_inj).2
  let L : List (ZMod (2 * S + 1)) := List.ofFn f
  have hL_nodup : L.Nodup := List.nodup_ofFn.mpr hf_inj
  have hL_mem (l : ZMod (2 * S + 1)) : l ∈ L :=
    let ⟨m, hm⟩ := hf_surj l; List.mem_ofFn.mpr ⟨m, hm⟩
  have hslice_mul (l : ZMod (2 * S + 1)) :
      sliceBondPerm S (oddBondPerm S * evenBondPerm S) l =
        sliceBondPerm S (oddBondPerm S) l * sliceBondPerm S (evenBondPerm S) l :=
    Equiv.ext fun q ↦ by
      obtain ⟨i, l', rfl⟩ := exists_necklaceSite S q
      by_cases hl : l' = l
      · subst hl; simp [sliceBondPerm_same]
      · simp [sliceBondPerm_ne S _ _ hl]
  have hperm : kineticPerm S = (L.map (sliceBondPerm S (oddBondPerm S * evenBondPerm S))).prod :=
    Equiv.ext fun q ↦ by
      obtain ⟨i, l, rfl⟩ := exists_necklaceSite S q
      rw [kineticPerm, longitudinalLiftPerm_necklaceSite,
        list_prod_sliceBondPerm_apply_mem S _ hL_nodup (hL_mem l) i]
  rw [kineticEvolutionOp_def, hperm, ← sitePermMonoidHom_apply, map_list_prod,
    List.map_map, List.map_ofFn]
  refine congr_arg List.prod (congr_arg List.ofFn (funext fun m ↦ ?_))
  dsimp only [Function.comp_apply, f]
  set l : ZMod (2 * S + 1) := ((-(S : ℤ) + m.val : ℤ) : ZMod (2 * S + 1))
  have hodd_swaps := sliceBondPerm_eq_prod_swaps S (oddBondPerm S) l (oddChainSite S)
    (evenChainSite S) (oddChainSite_injective S) (evenChainSite_injective S)
    (oddChainSite_ne_evenChainSite S) (oddBondPerm_oddChainSite S) (oddBondPerm_evenChainSite S)
    (eq_oddChainSite_or_evenChainSite S)
  have heven_swaps := sliceBondPerm_eq_prod_swaps S (evenBondPerm S) l (evenChainSite S)
    (fun z ↦ oddChainSite S (z + 1)) (evenChainSite_injective S)
    ((oddChainSite_injective S).comp (add_left_injective 1))
    (fun z z' ↦ (oddChainSite_ne_evenChainSite S _ z).symm) (evenBondPerm_evenChainSite S)
    (fun z ↦ by simp) (fun i ↦ (eq_oddChainSite_or_evenChainSite S i).symm.imp id
      fun ⟨z, hz⟩ ↦ ⟨z - 1, by simpa [sub_add_cancel] using hz⟩)
  rw [hslice_mul, map_mul, hodd_swaps, heven_swaps, map_list_prod, map_list_prod,
    List.map_ofFn, List.map_ofFn]
  congr 1 <;> exact congr_arg List.prod (congr_arg List.ofFn (funext fun k ↦ by
    dsimp only [Function.comp_apply]; rw [sitePermMonoidHom_apply, spinExchangeOp_def]))

/-- Exact $S$-step periodicity `(kineticEvolutionOp S) ^ S = 1`. -/
@[simp] theorem kineticEvolutionOp_pow_self (S : ℕ) [NeZero S] :
    (kineticEvolutionOp S) ^ S = 1 := by
  rw [kineticEvolutionOp_def, ← sitePermOp_pow, kineticPerm_pow_self, sitePermOp_one]

/-- Unitarity of `qubitOpMatrix (kineticEvolutionOp S)`. -/
@[simp] theorem qubitOpMatrix_kineticEvolutionOp_mem_unitaryGroup (S : ℕ) [NeZero S] :
    qubitOpMatrix (kineticEvolutionOp S) ∈
      Matrix.unitaryGroup (Fin (necklaceNumQubits S) → Bool) ℂ := by
  rw [kineticEvolutionOp_def]; exact qubitOpMatrix_sitePermOp_mem_unitaryGroup (kineticPerm S)

/-- Discrete Fourier polynomial Hamiltonian $\hat H_{\mathrm{kin}}$ generating
`kineticEvolutionOp S`. -/
noncomputable def kineticHamiltonian (S : ℕ) [NeZero S] (T : ℝ) :
    Matrix (Fin (necklaceNumQubits S) → Bool) (Fin (necklaceNumQubits S) → Bool) ℂ :=
  periodicMatrixHamiltonian S T (qubitOpMatrix (kineticEvolutionOp S))
theorem kineticHamiltonian_def (S : ℕ) [NeZero S] (T : ℝ) :
    kineticHamiltonian S T =
      periodicMatrixHamiltonian S T (qubitOpMatrix (kineticEvolutionOp S)) := by rfl

private lemma qubitOpMatrix_kineticEvolutionOp_pow_self (S : ℕ) [NeZero S] :
    qubitOpMatrix (kineticEvolutionOp S) ^ S = 1 := by
  rw [← qubitOpMatrix_pow, kineticEvolutionOp_pow_self, qubitOpMatrix_one]

/-- `kineticHamiltonian S T` is Hermitian for all $S \ne 0$ and $T \in \mathbb{R}$. -/
theorem isHermitian_kineticHamiltonian (S : ℕ) [NeZero S] (T : ℝ) :
    (kineticHamiltonian S T).IsHermitian := by
  rw [kineticHamiltonian_def]
  exact isHermitian_periodicMatrixHamiltonian T
    (qubitOpMatrix_kineticEvolutionOp_mem_unitaryGroup S)
    (qubitOpMatrix_kineticEvolutionOp_pow_self S)

/-- `kineticHamiltonian S T` lies in the $\mathbb{C}$-subalgebra generated by
$\hat U_{\mathrm{kin}}$ and $\hat U_{\mathrm{kin}}^\dagger$. -/
theorem kineticHamiltonian_mem_adjoin (S : ℕ) [NeZero S] (T : ℝ) :
    kineticHamiltonian S T ∈ Algebra.adjoin ℂ
      ({qubitOpMatrix (kineticEvolutionOp S), (qubitOpMatrix (kineticEvolutionOp S))ᴴ} :
        Set _) := by
  rw [kineticHamiltonian_def]; exact periodicMatrixHamiltonian_mem_adjoin S T _

/-- Exact time-$T$ unitary reconstruction
$\exp(-i T \hat H_{\mathrm{kin}}) = \hat U_{\mathrm{kin}}$ for $T \ne 0$. -/
theorem exp_neg_I_smul_kineticHamiltonian (S : ℕ) [NeZero S] {T : ℝ} (hT : T ≠ 0) :
    NormedSpace.exp (-(Complex.I * (T : ℂ)) • kineticHamiltonian S T) =
      qubitOpMatrix (kineticEvolutionOp S) := by
  rw [kineticHamiltonian_def]
  exact exp_neg_I_smul_periodicMatrixHamiltonian hT (qubitOpMatrix_kineticEvolutionOp_pow_self S)

/-- Chiral transport of single-spin-up states under `kineticEvolutionOp S`: odd-sublattice
necklaces move left (`k + 1 ↦ k`) and even-sublattice necklaces move right (`k - 1 ↦ k`). -/
@[simp] theorem kineticEvolutionOp_chiralNecklaceKet (S : ℕ) [NeZero S]
    (p : (ZMod S → ZMod (2 * S + 1)) × (ZMod S → ZMod (2 * S + 1))) :
    kineticEvolutionOp S (chiralNecklaceKet S p) =
      chiralNecklaceKet S (fun k ↦ p.1 (k + 1), fun k ↦ p.2 (k - 1)) := by
  rw [kineticEvolutionOp_def, chiralNecklaceKet_def, sitePermOp_ket, chiralNecklaceKet_def]
  congr 1; ext q; obtain ⟨i, l, rfl⟩ := exists_necklaceSite S q
  rw [kineticPerm, longitudinalLiftPerm_symm, ← Equiv.Perm.inv_def, mul_inv_rev,
    Equiv.Perm.inv_def, Equiv.Perm.inv_def, oddBondPerm_symm, evenBondPerm_symm]
  rcases eq_oddChainSite_or_evenChainSite S i with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> simp

/-- Full one-step Dirac cellular automaton update operator
$\hat U_{\mathrm{kin}} \prod_{k=1}^S \hat{\mathcal{M}}(k)$ on `NecklaceSpace S`. -/
noncomputable def diracAutomatonOp (S : ℕ) [NeZero S] :
    NecklaceSpace S →ₗ[ℂ] NecklaceSpace S :=
  kineticEvolutionOp S * totalScatteringOp S
theorem diracAutomatonOp_def (S : ℕ) [NeZero S] :
    diracAutomatonOp S = kineticEvolutionOp S * totalScatteringOp S := by rfl

/-- **Main Deterministic Dirac Cellular Automaton Theorem**: one step of `diracAutomatonOp S` maps
any chiral single-spin-up ket `chiralNecklaceKet S p` deterministically (with zero quantum
superpositions) to `chiralNecklaceKet S (discreteDiracStep S 1 p)`. -/
@[simp] theorem diracAutomatonOp_chiralNecklaceKet (S : ℕ) [NeZero S]
    (p : (ZMod S → ZMod (2 * S + 1)) × (ZMod S → ZMod (2 * S + 1))) :
    diracAutomatonOp S (chiralNecklaceKet S p) =
      chiralNecklaceKet S (discreteDiracStep S 1 p) := by
  rw [diracAutomatonOp_def, mul_apply_eq_comp, totalScatteringOp_chiralNecklaceKet,
    kineticEvolutionOp_chiralNecklaceKet]
  congr 1; ext k <;> simp [discreteDiracStep_fst_apply, discreteDiracStep_snd_apply]

/-- Iterated $n$-step deterministic Dirac cellular automaton evolution on chiral single-spin-up
states reproduces `discreteDiracOrbit S 1 p₀ n` at every time step $n \in \mathbb{N}$. -/
theorem diracAutomatonOp_pow_chiralNecklaceKet (S : ℕ) [NeZero S]
    (p₀ : (ZMod S → ZMod (2 * S + 1)) × (ZMod S → ZMod (2 * S + 1))) (n : ℕ) :
    ((diracAutomatonOp S) ^ n) (chiralNecklaceKet S p₀) =
      chiralNecklaceKet S (discreteDiracOrbit S 1 p₀ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, diracAutomatonOp_chiralNecklaceKet,
      discreteDiracOrbit_succ]

/-- Deterministic backward one-step uniqueness on chiral single-spin-up states: every target state
`chiralNecklaceKet S q` has a unique single-spin-up predecessor under `diracAutomatonOp S`, given
explicitly by `(discreteDiracModEquiv S).symm q`. -/
theorem existsUnique_chiralNecklaceKet_diracAutomatonOp (S : ℕ) [NeZero S]
    (q : (ZMod S → ZMod (2 * S + 1)) × (ZMod S → ZMod (2 * S + 1))) :
    ∃! p : (ZMod S → ZMod (2 * S + 1)) × (ZMod S → ZMod (2 * S + 1)),
      diracAutomatonOp S (chiralNecklaceKet S p) = chiralNecklaceKet S q := by
  refine ⟨(discreteDiracModEquiv S).symm q, ?_, fun p hp ↦ ?_⟩
  · dsimp only
    rw [diracAutomatonOp_chiralNecklaceKet, ← discreteDiracModEquiv_apply,
      LinearEquiv.apply_symm_apply]
  · dsimp only at hp
    rw [diracAutomatonOp_chiralNecklaceKet, chiralNecklaceKet_inj,
      ← discreteDiracModEquiv_apply] at hp
    exact (discreteDiracModEquiv S).eq_symm_apply.mpr hp

/-- Total number of up Ising spins (`false`, $s = +1$) on the $(2S)(2S + 1)$-qubit torus. -/
def torusSpinUpCount (S : ℕ) (x : Fin (necklaceNumQubits S) → Bool) : ℕ :=
  (Finset.univ.filter fun q : Fin (necklaceNumQubits S) ↦ x q = false).card
theorem torusSpinUpCount_def (S : ℕ) (x : Fin (necklaceNumQubits S) → Bool) :
    torusSpinUpCount S x =
      (Finset.univ.filter fun q : Fin (necklaceNumQubits S) ↦ x q = false).card := by rfl

/-- Total number of down Ising spins (`true`, $s = -1$) on the $(2S)(2S + 1)$-qubit torus. -/
def torusSpinDownCount (S : ℕ) (x : Fin (necklaceNumQubits S) → Bool) : ℕ :=
  (Finset.univ.filter fun q : Fin (necklaceNumQubits S) ↦ x q = true).card
theorem torusSpinDownCount_def (S : ℕ) (x : Fin (necklaceNumQubits S) → Bool) :
    torusSpinDownCount S x =
      (Finset.univ.filter fun q : Fin (necklaceNumQubits S) ↦ x q = true).card := by rfl

/-- Every single-spin-up torus configuration `encodeNecklace S pos` has exactly $2S$ up spins. -/
@[simp] theorem torusSpinUpCount_encodeNecklace (S : ℕ)
    (pos : Fin (2 * S) → ZMod (2 * S + 1)) :
    torusSpinUpCount S (encodeNecklace S pos) = 2 * S := by
  rw [torusSpinUpCount_def]
  have hbij : Finset.card (Finset.univ.filter fun q ↦ encodeNecklace S pos q = false) =
      Finset.card (Finset.univ : Finset (Fin (2 * S))) := by
    refine Finset.card_bij (fun q _ ↦ ((necklaceSiteEquiv S).symm q).1)
      (fun _ _ ↦ Finset.mem_univ _) (fun q₁ hq₁ q₂ hq₂ h ↦ ?_)
      (fun i _ ↦ ⟨necklaceSite S i (pos i), by simp, by simp⟩)
    obtain ⟨i₁, l₁, rfl⟩ := exists_necklaceSite S q₁
    obtain ⟨i₂, l₂, rfl⟩ := exists_necklaceSite S q₂
    simp only [necklaceSiteEquiv_symm_necklaceSite] at h; subst h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, encodeNecklace_necklaceSite,
      decide_eq_false_iff_not, not_not] at hq₁ hq₂
    rw [hq₁, hq₂]
  rw [hbij, Finset.card_fin]

/-- Every single-spin-up torus configuration `encodeNecklace S pos` has $(2S)^2$ down spins. -/
@[simp] theorem torusSpinDownCount_encodeNecklace (S : ℕ)
    (pos : Fin (2 * S) → ZMod (2 * S + 1)) :
    torusSpinDownCount S (encodeNecklace S pos) = (2 * S) * (2 * S) := by
  have htot : torusSpinUpCount S (encodeNecklace S pos) +
      torusSpinDownCount S (encodeNecklace S pos) = necklaceNumQubits S := by
    rw [torusSpinUpCount_def, torusSpinDownCount_def]
    have hcomp : (Finset.univ.filter fun q ↦ encodeNecklace S pos q = true) =
        (Finset.univ.filter fun q ↦ ¬ (encodeNecklace S pos q = false)) := by
      ext q; cases encodeNecklace S pos q <;> simp
    rw [hcomp, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have hnum : (2 * S) * (2 * S + 1) = 2 * S + (2 * S) * (2 * S) := by ring
  change torusSpinUpCount S (encodeNecklace S pos) +
    torusSpinDownCount S (encodeNecklace S pos) = (2 * S) * (2 * S + 1) at htot
  rw [torusSpinUpCount_encodeNecklace, hnum] at htot
  exact Nat.add_left_cancel htot

/-- Conservation of total spin-up count $2S$ across all $n$-step Dirac automaton trajectories. -/
@[simp] theorem torusSpinUpCount_diracAutomatonOp_pow (S : ℕ)
    (p₀ : (ZMod S → ZMod (2 * S + 1)) × (ZMod S → ZMod (2 * S + 1))) (n : ℕ) :
    torusSpinUpCount S (encodeChiralNecklace S (discreteDiracOrbit S 1 p₀ n)) = 2 * S := by
  rw [encodeChiralNecklace_def, torusSpinUpCount_encodeNecklace]

/-- Conservation of total spin-down count $(2S)^2$ across all $n$-step Dirac automaton
trajectories. -/
@[simp] theorem torusSpinDownCount_diracAutomatonOp_pow (S : ℕ)
    (p₀ : (ZMod S → ZMod (2 * S + 1)) × (ZMod S → ZMod (2 * S + 1))) (n : ℕ) :
    torusSpinDownCount S (encodeChiralNecklace S (discreteDiracOrbit S 1 p₀ n)) =
      (2 * S) * (2 * S) := by
  rw [encodeChiralNecklace_def, torusSpinDownCount_encodeNecklace]

/-- Reduction of an integer chiral profile `(sL, sR) : (ZMod S → ℤ) × (ZMod S → ℤ)` modulo
$2S + 1$ onto the transverse torus necklaces. -/
def intChiralToMod (S : ℕ) (p : (ZMod S → ℤ) × (ZMod S → ℤ)) :
    (ZMod S → ZMod (2 * S + 1)) × (ZMod S → ZMod (2 * S + 1)) :=
  (fun k ↦ (p.1 k : ZMod (2 * S + 1)), fun k ↦ (p.2 k : ZMod (2 * S + 1)))
theorem intChiralToMod_def (S : ℕ) (p : (ZMod S → ℤ) × (ZMod S → ℤ)) :
    intChiralToMod S p =
      (fun k ↦ (p.1 k : ZMod (2 * S + 1)), fun k ↦ (p.2 k : ZMod (2 * S + 1))) := by rfl
@[simp, grind =] theorem intChiralToMod_fst_apply (S : ℕ) (p : (ZMod S → ℤ) × (ZMod S → ℤ))
    (k : ZMod S) : (intChiralToMod S p).1 k = (p.1 k : ZMod (2 * S + 1)) := by rfl
@[simp, grind =] theorem intChiralToMod_snd_apply (S : ℕ) (p : (ZMod S → ℤ) × (ZMod S → ℤ))
    (k : ZMod S) : (intChiralToMod S p).2 k = (p.2 k : ZMod (2 * S + 1)) := by rfl

/-- Compatibility of `intChiralToMod S` with $n$-step discrete Dirac trajectories at $\mu = 1$. -/
theorem discreteDiracOrbit_intChiralToMod (S : ℕ) (p₀ : (ZMod S → ℤ) × (ZMod S → ℤ)) (n : ℕ) :
    discreteDiracOrbit S (1 : ZMod (2 * S + 1)) (intChiralToMod S p₀) n =
      intChiralToMod S (discreteDiracOrbit S (1 : ℤ) p₀ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [discreteDiracOrbit_succ, ih, discreteDiracOrbit_succ]; ext k <;> simp

/-- Exact non-wrapping integer Dirac readout on odd sites: whenever the integer left-mover
trajectory value `(discreteDiracOrbit S 1 p₀ n).1 k` lies in $[-S, S]$, measuring
`transversePosOp S (oddChainSite S k)` on the $n$-step torus automaton state returns that exact
integer eigenvalue. -/
theorem transversePosOp_diracAutomatonOp_pow_odd (S : ℕ) [NeZero S]
    (p₀ : (ZMod S → ℤ) × (ZMod S → ℤ)) (n : ℕ) (k : ZMod S)
    (h_lo : -(S : ℤ) ≤ (discreteDiracOrbit S (1 : ℤ) p₀ n).1 k)
    (h_hi : (discreteDiracOrbit S (1 : ℤ) p₀ n).1 k ≤ (S : ℤ)) :
    transversePosOp S (oddChainSite S k)
        (((diracAutomatonOp S) ^ n) (chiralNecklaceKet S (intChiralToMod S p₀))) =
      (((discreteDiracOrbit S (1 : ℤ) p₀ n).1 k : ℤ) : ℂ) •
        (((diracAutomatonOp S) ^ n) (chiralNecklaceKet S (intChiralToMod S p₀))) := by
  rw [diracAutomatonOp_pow_chiralNecklaceKet, discreteDiracOrbit_intChiralToMod,
    transversePosOp_chiralNecklaceKet_odd, intChiralToMod_fst_apply,
    valMinAbs_intCast_of_mem_Icc h_lo h_hi]

/-- Exact non-wrapping integer Dirac readout on even sites: whenever the integer right-mover
trajectory value `(discreteDiracOrbit S 1 p₀ n).2 k` lies in $[-S, S]$, measuring
`transversePosOp S (evenChainSite S k)` on the $n$-step torus automaton state returns that exact
integer eigenvalue. -/
theorem transversePosOp_diracAutomatonOp_pow_even (S : ℕ) [NeZero S]
    (p₀ : (ZMod S → ℤ) × (ZMod S → ℤ)) (n : ℕ) (k : ZMod S)
    (h_lo : -(S : ℤ) ≤ (discreteDiracOrbit S (1 : ℤ) p₀ n).2 k)
    (h_hi : (discreteDiracOrbit S (1 : ℤ) p₀ n).2 k ≤ (S : ℤ)) :
    transversePosOp S (evenChainSite S k)
        (((diracAutomatonOp S) ^ n) (chiralNecklaceKet S (intChiralToMod S p₀))) =
      (((discreteDiracOrbit S (1 : ℤ) p₀ n).2 k : ℤ) : ℂ) •
        (((diracAutomatonOp S) ^ n) (chiralNecklaceKet S (intChiralToMod S p₀))) := by
  rw [diracAutomatonOp_pow_chiralNecklaceKet, discreteDiracOrbit_intChiralToMod,
    transversePosOp_chiralNecklaceKet_even, intChiralToMod_snd_apply,
    valMinAbs_intCast_of_mem_Icc h_lo h_hi]

/-! ### Section 5: Concrete $S = 3$ Torus Scattering and Transport Examples -/

/-- Heavy-dot intermediate scattering on $S = 3$ (`ZMod 7`, transverse range $[-3, 3]$): initial
positions $(-1, 2)$ at `(evenChainSite 3 k, oddChainSite 3 (k + 1))` scatter under
`scatteringOp 3 k` to centered transverse eigenvalues $(1, 3)$. -/
theorem scatteringOp_three_heavyDot (k : ZMod 3) (pos : Fin 6 → ZMod 7)
    (heven : pos (evenChainSite 3 k) = -1) (hodd : pos (oddChainSite 3 (k + 1)) = 2) :
    transversePosOp 3 (evenChainSite 3 k) (scatteringOp 3 k (necklaceKet 3 pos)) =
        (1 : ℂ) • scatteringOp 3 k (necklaceKet 3 pos) ∧
      transversePosOp 3 (oddChainSite 3 (k + 1)) (scatteringOp 3 k (necklaceKet 3 pos)) =
        (3 : ℂ) • scatteringOp 3 k (necklaceKet 3 pos) := by
  rw [scatteringOp_necklaceKet, transversePosOp_necklaceKet, transversePosOp_necklaceKet,
    Function.update_self, Function.update_of_ne (oddChainSite_ne_evenChainSite 3 (k + 1) k).symm,
    Function.update_self, heven, hodd,
    show ((-1 : ZMod 7) + 2).valMinAbs = 1 by decide,
    show ((2 : ZMod 7) - (-1)).valMinAbs = 3 by decide]
  simp

/-- Heavy-dot full one-step update on $S = 3$: initial positions $(-1, 2)$ at
`(evenChainSite 3 k, oddChainSite 3 (k + 1))` arrive after `diracAutomatonOp 3` as eigenvalue $1$
at `evenChainSite 3 (k + 1)` and eigenvalue $3$ at `oddChainSite 3 k`. -/
theorem diracAutomatonOp_three_heavyDot (k : ZMod 3)
    (p : (ZMod 3 → ZMod 7) × (ZMod 3 → ZMod 7))
    (heven : p.2 k = -1) (hodd : p.1 (k + 1) = 2) :
    transversePosOp 3 (evenChainSite 3 (k + 1)) (diracAutomatonOp 3 (chiralNecklaceKet 3 p)) =
        (1 : ℂ) • diracAutomatonOp 3 (chiralNecklaceKet 3 p) ∧
      transversePosOp 3 (oddChainSite 3 k) (diracAutomatonOp 3 (chiralNecklaceKet 3 p)) =
        (3 : ℂ) • diracAutomatonOp 3 (chiralNecklaceKet 3 p) := by
  rw [diracAutomatonOp_chiralNecklaceKet, transversePosOp_chiralNecklaceKet_even,
    transversePosOp_chiralNecklaceKet_odd, discreteDiracStep_snd_add_one,
    discreteDiracStep_fst_apply, one_mul, one_mul, heven, hodd,
    show ((-1 : ZMod 7) + 2).valMinAbs = 1 by decide,
    show ((2 : ZMod 7) - (-1)).valMinAbs = 3 by decide]
  simp

/-- Explicit vertical periodic wrap-around in `ZMod 7`: $-2 + (-3) \equiv +2 \pmod{7}$ and
$-3 - (-2) \equiv -1 \pmod{7}$ in centered `valMinAbs` coordinates on $[-3, 3]$. -/
theorem zmod_seven_cross_wrap_valMinAbs :
    ((-2 : ZMod 7) + (-3 : ZMod 7)).valMinAbs = 2 ∧
      ((-3 : ZMod 7) - (-2 : ZMod 7)).valMinAbs = -1 := by decide

/-- Cross intermediate scattering on $S = 3$ with vertical periodic wrap-around: initial positions
$(-2, -3)$ at `(evenChainSite 3 k, oddChainSite 3 (k + 1))` scatter under `scatteringOp 3 k` to
centered transverse eigenvalues $(2, -1)$. -/
theorem scatteringOp_three_cross (k : ZMod 3) (pos : Fin 6 → ZMod 7)
    (heven : pos (evenChainSite 3 k) = -2) (hodd : pos (oddChainSite 3 (k + 1)) = -3) :
    transversePosOp 3 (evenChainSite 3 k) (scatteringOp 3 k (necklaceKet 3 pos)) =
        (2 : ℂ) • scatteringOp 3 k (necklaceKet 3 pos) ∧
      transversePosOp 3 (oddChainSite 3 (k + 1)) (scatteringOp 3 k (necklaceKet 3 pos)) =
        (-1 : ℂ) • scatteringOp 3 k (necklaceKet 3 pos) := by
  rw [scatteringOp_necklaceKet, transversePosOp_necklaceKet, transversePosOp_necklaceKet,
    Function.update_self, Function.update_of_ne (oddChainSite_ne_evenChainSite 3 (k + 1) k).symm,
    Function.update_self, heven, hodd, zmod_seven_cross_wrap_valMinAbs.1,
    zmod_seven_cross_wrap_valMinAbs.2]
  simp

/-- Cross full one-step update on $S = 3$ with vertical periodic wrap-around: initial positions
$(-2, -3)$ at `(evenChainSite 3 k, oddChainSite 3 (k + 1))` arrive after `diracAutomatonOp 3` as
eigenvalue $2$ at `evenChainSite 3 (k + 1)` and eigenvalue $-1$ at `oddChainSite 3 k`. -/
theorem diracAutomatonOp_three_cross (k : ZMod 3)
    (p : (ZMod 3 → ZMod 7) × (ZMod 3 → ZMod 7))
    (heven : p.2 k = -2) (hodd : p.1 (k + 1) = -3) :
    transversePosOp 3 (evenChainSite 3 (k + 1)) (diracAutomatonOp 3 (chiralNecklaceKet 3 p)) =
        (2 : ℂ) • diracAutomatonOp 3 (chiralNecklaceKet 3 p) ∧
      transversePosOp 3 (oddChainSite 3 k) (diracAutomatonOp 3 (chiralNecklaceKet 3 p)) =
        (-1 : ℂ) • diracAutomatonOp 3 (chiralNecklaceKet 3 p) := by
  rw [diracAutomatonOp_chiralNecklaceKet, transversePosOp_chiralNecklaceKet_even,
    transversePosOp_chiralNecklaceKet_odd, discreteDiracStep_snd_add_one,
    discreteDiracStep_fst_apply, one_mul, one_mul, heven, hodd,
    zmod_seven_cross_wrap_valMinAbs.1, zmod_seven_cross_wrap_valMinAbs.2]
  simp

/-- Concrete unconditional $S = 3$ chiral profile witnesses realizing both initial conditions on
bond $k = 0$ simultaneously with zero external hypotheses. -/
theorem diracAutomatonOp_three_concrete_examples :
    let pHeavy : (ZMod 3 → ZMod 7) × (ZMod 3 → ZMod 7) := (fun _ ↦ 2, fun _ ↦ -1)
    let pCross : (ZMod 3 → ZMod 7) × (ZMod 3 → ZMod 7) := (fun _ ↦ -3, fun _ ↦ -2)
    (transversePosOp 3 (evenChainSite 3 1) (diracAutomatonOp 3 (chiralNecklaceKet 3 pHeavy)) =
        (1 : ℂ) • diracAutomatonOp 3 (chiralNecklaceKet 3 pHeavy) ∧
      transversePosOp 3 (oddChainSite 3 0) (diracAutomatonOp 3 (chiralNecklaceKet 3 pHeavy)) =
        (3 : ℂ) • diracAutomatonOp 3 (chiralNecklaceKet 3 pHeavy)) ∧
    (transversePosOp 3 (evenChainSite 3 1) (diracAutomatonOp 3 (chiralNecklaceKet 3 pCross)) =
        (2 : ℂ) • diracAutomatonOp 3 (chiralNecklaceKet 3 pCross) ∧
      transversePosOp 3 (oddChainSite 3 0) (diracAutomatonOp 3 (chiralNecklaceKet 3 pCross)) =
        (-1 : ℂ) • diracAutomatonOp 3 (chiralNecklaceKet 3 pCross)) :=
  ⟨by simpa using diracAutomatonOp_three_heavyDot 0 (fun _ ↦ 2, fun _ ↦ -1) rfl rfl,
   by simpa using diracAutomatonOp_three_cross 0 (fun _ ↦ -3, fun _ ↦ -2) rfl rfl⟩

end Papers.arxiv_2504_06883
