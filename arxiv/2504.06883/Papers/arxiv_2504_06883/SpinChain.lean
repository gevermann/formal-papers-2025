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

public import PaperLib.LinearAlgebra.QuantumInformation.Basic
public import Mathlib.Data.ZMod.Basic

import PaperLib.LinearAlgebra.Matrix.AlternatingCirculant

/-!
# Periodic Ising Spin Chain, Pauli Exchange Operators, and Block Variables

Formalizes Appendix A.2 of Hans-Thomas Elze, *"The Dirac Equation, Mass and Arithmetic by
Permutations of Automaton States"* (`arXiv:2504.06883v1`):
1. **Site permutations and spin exchanges**: unitary action `sitePermOp`
   (`sitePermLinearIsometryEquiv`) on `QuantumInformation.QubitSpace n`, ontological basis action
   `sitePermOp_ket`, `spinExchangeOp`, involution, disjoint commutativity, overlapping
   non-commutativity, and Dirac's Pauli spin-exchange identity `spinExchangeOp_eq_pauli`.
2. **Periodic $2S$-site chain and staggered evolution $\hat U$**: `periodicChainSite`,
   `oddChainSite`, `evenChainSite`, `oddBondPerm`, `evenBondPerm`, `chainEvolutionOp`,
   `chainUpdateConfig`, $l$-step chiral transport, $S$-step periodicity, finite signal velocity,
   and odd/even spin-up conservation laws.
3. **Occupation numbers and block variables**: `occupationNumber`, `chainOccupation`,
   `chainNumberOp`, `blockTransform`, `iteratedBlock`, sharp `Odd S` invertibility
   `blockTransform_bijective_iff` (`blockTransformEquiv`), and the $S = 2$ collision
   `exists_ne_blockTransform_chainOccupation_two`.

## Main declarations

- `Papers.arxiv_2504_06883.sitePermOp`, `Papers.arxiv_2504_06883.sitePermLinearIsometryEquiv`,
  `Papers.arxiv_2504_06883.spinExchangeOp`, `Papers.arxiv_2504_06883.spinExchangeOp_eq_pauli`
- `Papers.arxiv_2504_06883.periodicChainSite`, `Papers.arxiv_2504_06883.oddChainSite`,
  `Papers.arxiv_2504_06883.evenChainSite`, `Papers.arxiv_2504_06883.oddBondPerm`,
  `Papers.arxiv_2504_06883.evenBondPerm`, `Papers.arxiv_2504_06883.chainEvolutionOp`,
  `Papers.arxiv_2504_06883.chainUpdateConfig`
- `Papers.arxiv_2504_06883.occupationNumber`, `Papers.arxiv_2504_06883.chainOccupation`,
  `Papers.arxiv_2504_06883.chainNumberOp`, `Papers.arxiv_2504_06883.blockTransform`,
  `Papers.arxiv_2504_06883.iteratedBlock`, `Papers.arxiv_2504_06883.blockTransformEquiv`,
  `Papers.arxiv_2504_06883.blockTransform_bijective_iff`,
  `Papers.arxiv_2504_06883.exists_ne_blockTransform_chainOccupation_two`

## Source correspondence

- `entropy-3548001.tex` (`arXiv:2504.06883v1`):
  - `\label{A5}`: `card_ontologicalStates`, `periodicChainSite`, `sitePermOp`, `sitePermOp_ket`,
    `spinExchangeOp`, `spinExchangeOp_ket`, `evenBondSwap_last`.
  - `\label{A6}`: `spinExchangeOp_mul_self`, `commutatorOp_spinExchangeOp_ne_zero`,
    `spinExchangeOp_eq_pauli`.
  - `\label{A7}`, `\label{fig2}` (Top): `oddBondPerm`, `evenBondPerm`, `commute_oddBondSwap`,
    `commute_evenBondSwap`, `sitePermOp_oddBondPerm_eq_prod`, `sitePermOp_evenBondPerm_eq_prod`,
    `chainEvolutionOp`, `chainEvolutionOp_eq_prod_spinExchangeOp`, `chainEvolutionOp_ket`,
    `chainUpdateConfig_oddChainSite`, `chainUpdateConfig_evenChainSite`,
    `iterate_chainUpdateConfig_oddChainSite`, `iterate_chainUpdateConfig_evenChainSite`,
    `chainEvolutionOp_pow_self`, `iterate_chainUpdateConfig_self`,
    `chainUpdateConfig_bitFlip_oddChainSite`, `chainUpdateConfig_bitFlip_evenChainSite`,
    `oddSpinUpCount_chainUpdateConfig`, `evenSpinUpCount_chainUpdateConfig`.
  - `\label{A8}`: `occupationNumber`, `occupationNumber_eq_zero_or_one`, `chainOccupation`,
    `chainNumberOp`, `chainNumberOp_ket`.
  - `\label{A9}`, `\label{fig2}` (Bottom): `blockTransform`, `blockTransform_oddChainSite`,
    `blockTransform_evenChainSite`, `iteratedBlock`, `exists_nat_le_two_pow_iteratedBlock`,
    `iteratedBlock_chainUpdateConfig_oddChainSite`,
    `iteratedBlock_chainUpdateConfig_evenChainSite`.

## Formalization Notes

- Appendix A.2, prose before `\label{A9}` (`arXiv:2504.06883v1`, line 825): states without parity
  restriction on $S$ that $\tilde n_k := n_k + n_{k+2}$ is invertible. Because it decouples into
  two $S$-site cyclic nearest-neighbor sums on odd and even sites, it is bijective iff `Odd S`
  (`blockTransform_bijective_iff`), colliding on binary occupations at $S = 2$
  (`exists_ne_blockTransform_chainOccupation_two`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2504_06883

open QuantumInformation
open scoped InnerProductSpace

/-! ### Qubit Site-Permutation and Spin-Exchange Operators -/

section SitePermAndExchange

/-- $\mathbb{C}$-linear site-permutation operator $(\hat P_\sigma \psi)(x) = \psi(x \circ \sigma)$.
-/
def sitePermOp {n : ℕ} (σ : Equiv.Perm (Fin n)) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  ⟨⟨fun ψ ↦ WithLp.toLp 2 (fun x ↦ ψ.ofLp (x ∘ σ)), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
lemma sitePermOp_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (ψ : QubitSpace n) :
    sitePermOp σ ψ = WithLp.toLp 2 (fun x ↦ ψ.ofLp (x ∘ σ)) := by rfl
@[simp, grind =] lemma sitePermOp_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (ψ : QubitSpace n)
    (x : Fin n → Bool) : (sitePermOp σ ψ).ofLp x = ψ.ofLp (x ∘ σ) := by rfl
@[simp] lemma sitePermOp_one {n : ℕ} : sitePermOp (1 : Equiv.Perm (Fin n)) = 1 := by ext ψ x; rfl
/-- Covariant multiplicativity: $\hat P_{\sigma \tau} = \hat P_\sigma \hat P_\tau$. -/
theorem sitePermOp_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    sitePermOp (σ * τ) = sitePermOp σ * sitePermOp τ := by ext ψ x; rfl
/-- Covariant monoid homomorphism $\sigma \mapsto \hat P_\sigma$ on `QubitSpace n`. -/
def sitePermMonoidHom (n : ℕ) : Equiv.Perm (Fin n) →* (QubitSpace n →ₗ[ℂ] QubitSpace n) :=
  ⟨⟨sitePermOp, sitePermOp_one⟩, sitePermOp_mul⟩
@[simp] lemma sitePermMonoidHom_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    sitePermMonoidHom n σ = sitePermOp σ := by rfl
lemma sitePermOp_pow {n : ℕ} (σ : Equiv.Perm (Fin n)) (m : ℕ) :
    sitePermOp (σ ^ m) = (sitePermOp σ) ^ m := map_pow (sitePermMonoidHom n) σ m

/-- Action of `sitePermOp σ` on an ontological basis state `ket x` (zero superpositions). -/
@[simp] theorem sitePermOp_ket {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → Bool) :
    sitePermOp σ (ket x) = ket (x ∘ σ.symm) := by
  ext y; have heq : (y ∘ σ = x) ↔ (y = x ∘ σ.symm) :=
    ⟨fun h ↦ by subst h; ext i; simp, fun h ↦ by subst h; ext i; simp⟩
  simp [sitePermOp_apply, ket_apply, heq]
/-- A periodic chain of $2S$ classical Ising spins has $2^{2S}$ ontological configurations. -/
theorem card_ontologicalStates (S : ℕ) : Fintype.card (Fin (2 * S) → Bool) = 2 ^ (2 * S) := by simp

private def bitstringPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n → Bool) :=
  ⟨fun x ↦ x ∘ σ, fun x ↦ x ∘ σ.symm, fun x ↦ by ext i; simp, fun x ↦ by ext i; simp⟩
/-- Every site permutation operator preserves the complex inner product on `QubitSpace n`. -/
theorem inner_sitePermOp {n : ℕ} (σ : Equiv.Perm (Fin n)) (ψ φ : QubitSpace n) :
    ⟪sitePermOp σ ψ, sitePermOp σ φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  simp only [PiLp.inner_apply, sitePermOp_apply]
  exact Fintype.sum_equiv (bitstringPerm σ) _ _ fun _ ↦ rfl

/-- Unitary $\mathbb{C}$-linear isometric equivalence on `QubitSpace n` induced by $\sigma$. -/
noncomputable def sitePermLinearIsometryEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n where
  toFun := sitePermOp σ
  invFun := sitePermOp σ.symm
  map_add' := map_add (sitePermOp σ)
  map_smul' := map_smul (sitePermOp σ)
  left_inv ψ := by
    change (sitePermOp σ.symm * sitePermOp σ) ψ = ψ
    rw [← sitePermOp_mul, ← Equiv.Perm.inv_def, inv_mul_cancel, sitePermOp_one, one_apply_eq_self]
  right_inv ψ := by
    change (sitePermOp σ * sitePermOp σ.symm) ψ = ψ
    rw [← sitePermOp_mul, ← Equiv.Perm.inv_def, mul_inv_cancel, sitePermOp_one, one_apply_eq_self]
  norm_map' ψ := by
    rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ]
    exact congr_arg (fun z : ℂ ↦ Real.sqrt (RCLike.re z)) (inner_sitePermOp σ ψ ψ)
@[simp] lemma sitePermLinearIsometryEquiv_apply {n : ℕ} (σ : Equiv.Perm (Fin n))
    (ψ : QubitSpace n) : sitePermLinearIsometryEquiv σ ψ = sitePermOp σ ψ := by rfl
@[simp] lemma sitePermLinearIsometryEquiv_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (sitePermLinearIsometryEquiv σ).symm = sitePermLinearIsometryEquiv σ.symm := by ext ψ x; rfl

/-- Two-site spin-exchange operator $\hat P_{ij}$ transposing spin variables at $i$ and $j$. -/
def spinExchangeOp {n : ℕ} (i j : Fin n) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  sitePermOp (Equiv.swap i j)
lemma spinExchangeOp_def {n : ℕ} (i j : Fin n) :
    spinExchangeOp i j = sitePermOp (Equiv.swap i j) := by rfl
@[simp, grind =] lemma spinExchangeOp_apply {n : ℕ} (i j : Fin n) (ψ : QubitSpace n)
    (x : Fin n → Bool) : (spinExchangeOp i j ψ).ofLp x = ψ.ofLp (x ∘ Equiv.swap i j) := by rfl
/-- Action of $\hat P_{ij}$ on a computational-basis ket $|x\rangle$. -/
@[simp] theorem spinExchangeOp_ket {n : ℕ} (i j : Fin n) (x : Fin n → Bool) :
    spinExchangeOp i j (ket x) = ket (x ∘ Equiv.swap i j) := by
  rw [spinExchangeOp_def, sitePermOp_ket, Equiv.symm_swap]
/-- Symmetry of the spin-exchange operator: $\hat P_{ij} = \hat P_{ji}$. -/
theorem spinExchangeOp_symm {n : ℕ} (i j : Fin n) : spinExchangeOp i j = spinExchangeOp j i := by
  rw [spinExchangeOp_def, spinExchangeOp_def, Equiv.swap_comm]
@[simp] lemma spinExchangeOp_self {n : ℕ} (i : Fin n) : spinExchangeOp i i = 1 := by
  rw [spinExchangeOp_def, Equiv.swap_self]; exact sitePermOp_one
/-- Every spin-exchange operator is an involution: $\hat P_{ij}^2 = 1$. -/
@[simp] theorem spinExchangeOp_mul_self {n : ℕ} (i j : Fin n) :
    spinExchangeOp i j * spinExchangeOp i j = 1 := by
  rw [spinExchangeOp_def, ← sitePermOp_mul, Equiv.swap_mul_self, sitePermOp_one]

/-- Spin-exchange operators on disjoint site pairs commute. -/
theorem commute_spinExchangeOp_of_disjoint {n : ℕ} {i j k l : Fin n}
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    Commute (spinExchangeOp i j) (spinExchangeOp k l) := by
  have hperm : Equiv.swap i j * Equiv.swap k l = Equiv.swap k l * Equiv.swap i j := by
    ext m; simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_def]
    split_ifs <;> subst_vars <;> first | rfl | contradiction
  rw [Commute, SemiconjBy, spinExchangeOp_def, spinExchangeOp_def, ← sitePermOp_mul,
    ← sitePermOp_mul, hperm]

/-- Overlapping spin-exchange operators on three distinct sites do not commute. -/
theorem commutatorOp_spinExchangeOp_ne_zero {n : ℕ} {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    commutatorOp (spinExchangeOp i j) (spinExchangeOp j k) ≠ 0 := by
  intro h0; let x : Fin n → Bool := fun m ↦ decide (m = i)
  have hzy : (x ∘ Equiv.swap i j) ∘ Equiv.swap j k ≠ (x ∘ Equiv.swap j k) ∘ Equiv.swap i j := by
    intro h; have hk := congr_fun h k
    simp only [Function.comp_apply, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm, x, decide_true] at hk
    exact hij (of_decide_eq_true hk.symm).symm
  have heval := congr_arg (fun A : QubitSpace n →ₗ[ℂ] QubitSpace n ↦
    (A (ket x)).ofLp ((x ∘ Equiv.swap j k) ∘ Equiv.swap i j)) h0
  simp only [commutatorOp_apply, spinExchangeOp_ket, PiLp.sub_apply, ket_apply, hzy.symm,
    ↓reduceIte, LinearMap.zero_apply, WithLp.ofLp_zero, Pi.zero_apply] at heval
  norm_num at heval

private lemma bitFlip_bitFlip_eq_comp_swap {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    {x : Fin n → Bool} (hx : x i ≠ x j) : bitFlip j (bitFlip i x) = x ∘ Equiv.swap i j := by
  ext m; by_cases hmi : m = i
  · subst hmi; rw [bitFlip_ne _ hij, bitFlip_same, Function.comp_apply, Equiv.swap_apply_left]
    cases hxi : x m <;> cases hxj : x j <;> simp_all
  · by_cases hmj : m = j
    · subst hmj; rw [bitFlip_same, bitFlip_ne _ hij.symm, Function.comp_apply,
        Equiv.swap_apply_right]; cases hxi : x i <;> cases hxm : x m <;> simp_all
    · rw [bitFlip_ne _ hmj, bitFlip_ne _ hmi, Function.comp_apply,
        Equiv.swap_apply_of_ne_of_ne hmi hmj]

/-- **Dirac Pauli Spin-Exchange Identity**: for distinct sites $i \ne j$,
$\hat P_{ij} = \frac{1}{2}(X_i X_j + Y_i Y_j + Z_i Z_j + 1)$. -/
theorem spinExchangeOp_eq_pauli {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    spinExchangeOp i j = (1 / 2 : ℂ) •
      (pauliXOp i * pauliXOp j + pauliYOp i * pauliYOp j + pauliZOp i * pauliZOp j + 1) := by
  ext ψ x
  simp only [spinExchangeOp_apply, LinearMap.smul_apply, LinearMap.add_apply, mul_apply_eq_comp,
    one_apply_eq_self, PiLp.smul_apply, PiLp.add_apply, pauliXOp_apply, pauliYOp_apply,
    pauliZOp_apply, bitFlip_ne x hij.symm, smul_eq_mul]
  have hI : (-Complex.I) * (-Complex.I) = (-1 : ℂ) := by rw [neg_mul_neg, Complex.I_mul_I]
  by_cases hxeq : x i = x j
  · have hswap : x ∘ Equiv.swap i j = x := by
      ext m; by_cases hmi : m = i
      · subst hmi; simp [hxeq]
      · by_cases hmj : m = j
        · subst hmj; simp [hxeq]
        · simp [Equiv.swap_apply_of_ne_of_ne hmi hmj]
    rw [hswap, ← hxeq]
    cases x i <;> · simp only [bitSpin_false, bitSpin_true, Complex.ofReal_one, Complex.ofReal_neg]
                    linear_combination (-(1 / 2 : ℂ) * ψ.ofLp (bitFlip j (bitFlip i x))) * hI
  · rw [← bitFlip_bitFlip_eq_comp_swap hij hxeq]
    cases hxi : x i <;> cases hxj : x j <;> simp_all only [ne_eq, not_true_eq_false, bitSpin_false,
      bitSpin_true, Complex.ofReal_one, Complex.ofReal_neg] <;>
      linear_combination ((1 / 2 : ℂ) * ψ.ofLp (bitFlip j (bitFlip i x))) * hI

end SitePermAndExchange

/-! ### Periodic $2S$-Site Chain Indexing and Staggered Evolution $\hat U$ -/

section PeriodicChainAndEvolution

/-- Periodic site index modulo $2S$ mapping $m \in \mathbb{Z}$ into `Fin (2 * S)`. -/
def periodicChainSite (S : ℕ) [NeZero S] (m : ℤ) : Fin (2 * S) :=
  ⟨(m % (2 * S : ℤ)).toNat, by
    have hpos : (0 : ℤ) < 2 * S := by have := NeZero.pos S; omega
    have := Int.emod_lt_of_pos m hpos; have := Int.emod_nonneg m hpos.ne'; omega⟩
@[simp] lemma val_periodicChainSite (S : ℕ) [NeZero S] (m : ℤ) :
    (periodicChainSite S m).val = (m % (2 * S : ℤ)).toNat := by rfl
/-- Periodic boundary condition $m + 2S \equiv m$ on `periodicChainSite S`. -/
@[simp] theorem periodicChainSite_add_two_mul (S : ℕ) [NeZero S] (m : ℤ) :
    periodicChainSite S (m + 2 * S) = periodicChainSite S m := by ext; simp [Int.add_emod_right]

/-- Embedding of the $k$-th odd chain site ($2k$, 1-indexed $2k_{\mathrm{paper}} - 1$). -/
def oddChainSite (S : ℕ) [NeZero S] (k : ZMod S) : Fin (2 * S) :=
  ⟨2 * k.val, by have := ZMod.val_lt k; omega⟩
/-- Embedding of the $k$-th even chain site ($2k + 1$, 1-indexed $2k_{\mathrm{paper}}$). -/
def evenChainSite (S : ℕ) [NeZero S] (k : ZMod S) : Fin (2 * S) :=
  ⟨2 * k.val + 1, by have := ZMod.val_lt k; omega⟩
@[simp] lemma val_oddChainSite (S : ℕ) [NeZero S] (k : ZMod S) :
    (oddChainSite S k).val = 2 * k.val := by rfl
@[simp] lemma val_evenChainSite (S : ℕ) [NeZero S] (k : ZMod S) :
    (evenChainSite S k).val = 2 * k.val + 1 := by rfl
/-- `oddChainSite S` is injective on `ZMod S`. -/
theorem oddChainSite_injective (S : ℕ) [NeZero S] : Function.Injective (oddChainSite S) :=
  fun _ _ h ↦ ZMod.val_injective S (by simpa using congr_arg Fin.val h)
/-- `evenChainSite S` is injective on `ZMod S`. -/
theorem evenChainSite_injective (S : ℕ) [NeZero S] : Function.Injective (evenChainSite S) :=
  fun _ _ h ↦ ZMod.val_injective S (by have hv := congr_arg Fin.val h; simp at hv; omega)
@[simp] lemma oddChainSite_inj {S : ℕ} [NeZero S] {k₁ k₂ : ZMod S} :
    oddChainSite S k₁ = oddChainSite S k₂ ↔ k₁ = k₂ := (oddChainSite_injective S).eq_iff
@[simp] lemma evenChainSite_inj {S : ℕ} [NeZero S] {k₁ k₂ : ZMod S} :
    evenChainSite S k₁ = evenChainSite S k₂ ↔ k₁ = k₂ := (evenChainSite_injective S).eq_iff
/-- Odd and even sublattice sites are disjoint for all $k, k' \in \mathbb{Z}/S\mathbb{Z}$. -/
theorem oddChainSite_ne_evenChainSite (S : ℕ) [NeZero S] (k k' : ZMod S) :
    oddChainSite S k ≠ evenChainSite S k' := fun h ↦ by
  have hv := congr_arg Fin.val h; simp at hv; omega

private def chainSiteEquiv (S : ℕ) [NeZero S] : ZMod S ⊕ ZMod S ≃ Fin (2 * S) where
  toFun | Sum.inl k => oddChainSite S k | Sum.inr k => evenChainSite S k
  invFun i := if i.val % 2 = 0 then Sum.inl ((i.val / 2 : ℕ) : ZMod S)
    else Sum.inr ((i.val / 2 : ℕ) : ZMod S)
  left_inv x := by rcases x with k | k <;> simp [Nat.mul_add_div]
  right_inv i := by
    have hlt : i.val / 2 < S := by have := i.isLt; omega
    by_cases hp : i.val % 2 = 0 <;>
      · simp only [hp, ↓reduceIte]; ext; simp [ZMod.val_natCast_of_lt hlt]; omega
/-- Every site in `Fin (2 * S)` is either `oddChainSite S k` or `evenChainSite S k`. -/
theorem eq_oddChainSite_or_evenChainSite (S : ℕ) [NeZero S] (i : Fin (2 * S)) :
    (∃ k : ZMod S, i = oddChainSite S k) ∨ (∃ k : ZMod S, i = evenChainSite S k) := by
  rcases (chainSiteEquiv S).surjective i with ⟨k | k, hk⟩
  · exact Or.inl ⟨k, hk.symm⟩
  · exact Or.inr ⟨k, hk.symm⟩

/-- Simultaneous odd-bond permutation swapping `oddChainSite S k` with `evenChainSite S k`. -/
def oddBondPerm (S : ℕ) [NeZero S] : Equiv.Perm (Fin (2 * S)) :=
  (chainSiteEquiv S).symm.trans ((Equiv.sumComm (ZMod S) (ZMod S)).trans (chainSiteEquiv S))
private def evenBondSumPerm (S : ℕ) : Equiv.Perm (ZMod S ⊕ ZMod S) where
  toFun | Sum.inl k => Sum.inr (k - 1) | Sum.inr k => Sum.inl (k + 1)
  invFun | Sum.inl k => Sum.inr (k - 1) | Sum.inr k => Sum.inl (k + 1)
  left_inv x := by rcases x with k | k <;> simp
  right_inv x := by rcases x with k | k <;> simp
/-- Simultaneous even-bond permutation swapping `evenChainSite S k` and `oddChainSite S (k + 1)`. -/
def evenBondPerm (S : ℕ) [NeZero S] : Equiv.Perm (Fin (2 * S)) :=
  (chainSiteEquiv S).symm.trans ((evenBondSumPerm S).trans (chainSiteEquiv S))

@[simp] lemma oddBondPerm_oddChainSite (S : ℕ) [NeZero S] (k : ZMod S) :
    oddBondPerm S (oddChainSite S k) = evenChainSite S k := by
  rw [oddBondPerm, Equiv.trans_apply, Equiv.trans_apply,
    show oddChainSite S k = chainSiteEquiv S (Sum.inl k) from rfl, Equiv.symm_apply_apply]; rfl
@[simp] lemma oddBondPerm_evenChainSite (S : ℕ) [NeZero S] (k : ZMod S) :
    oddBondPerm S (evenChainSite S k) = oddChainSite S k := by
  rw [oddBondPerm, Equiv.trans_apply, Equiv.trans_apply,
    show evenChainSite S k = chainSiteEquiv S (Sum.inr k) from rfl, Equiv.symm_apply_apply]; rfl
/-- `oddBondPerm S` is an involution on `Fin (2 * S)`. -/
theorem oddBondPerm_involutive (S : ℕ) [NeZero S] : Function.Involutive (oddBondPerm S) := fun i ↦
  by rcases eq_oddChainSite_or_evenChainSite S i with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> simp
@[simp] lemma oddBondPerm_symm (S : ℕ) [NeZero S] : (oddBondPerm S).symm = oddBondPerm S :=
  Equiv.ext fun i ↦ (oddBondPerm S).symm_apply_eq.mpr (oddBondPerm_involutive S i).symm

@[simp] lemma evenBondPerm_evenChainSite (S : ℕ) [NeZero S] (k : ZMod S) :
    evenBondPerm S (evenChainSite S k) = oddChainSite S (k + 1) := by
  rw [evenBondPerm, Equiv.trans_apply, Equiv.trans_apply,
    show evenChainSite S k = chainSiteEquiv S (Sum.inr k) from rfl, Equiv.symm_apply_apply]; rfl
@[simp] lemma evenBondPerm_oddChainSite (S : ℕ) [NeZero S] (k : ZMod S) :
    evenBondPerm S (oddChainSite S k) = evenChainSite S (k - 1) := by
  rw [evenBondPerm, Equiv.trans_apply, Equiv.trans_apply,
    show oddChainSite S k = chainSiteEquiv S (Sum.inl k) from rfl, Equiv.symm_apply_apply]; rfl
/-- `evenBondPerm S` is an involution on `Fin (2 * S)`. -/
theorem evenBondPerm_involutive (S : ℕ) [NeZero S] : Function.Involutive (evenBondPerm S) :=
  fun i ↦ by rcases eq_oddChainSite_or_evenChainSite S i with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> simp
@[simp] lemma evenBondPerm_symm (S : ℕ) [NeZero S] : (evenBondPerm S).symm = evenBondPerm S :=
  Equiv.ext fun i ↦ (evenBondPerm S).symm_apply_eq.mpr (evenBondPerm_involutive S i).symm

/-- Pairwise commutativity of all odd-bond spin-exchange operators $\hat P_{2k-1, 2k}$. -/
theorem commute_oddBondSwap (S : ℕ) [NeZero S] (k₁ k₂ : ZMod S) :
    Commute (spinExchangeOp (oddChainSite S k₁) (evenChainSite S k₁))
      (spinExchangeOp (oddChainSite S k₂) (evenChainSite S k₂)) := by
  by_cases hk : k₁ = k₂
  · subst hk; exact Commute.refl _
  · exact commute_spinExchangeOp_of_disjoint (oddChainSite_inj.not.mpr hk)
      (oddChainSite_ne_evenChainSite S k₁ k₂) (oddChainSite_ne_evenChainSite S k₂ k₁).symm
      (evenChainSite_inj.not.mpr hk)
/-- Pairwise commutativity of all even-bond spin-exchange operators $\hat P_{2k, 2k+1}$. -/
theorem commute_evenBondSwap (S : ℕ) [NeZero S] (k₁ k₂ : ZMod S) :
    Commute (spinExchangeOp (evenChainSite S k₁) (oddChainSite S (k₁ + 1)))
      (spinExchangeOp (evenChainSite S k₂) (oddChainSite S (k₂ + 1))) := by
  by_cases hk : k₁ = k₂
  · subst hk; exact Commute.refl _
  · exact commute_spinExchangeOp_of_disjoint (evenChainSite_inj.not.mpr hk)
      (oddChainSite_ne_evenChainSite S (k₂ + 1) k₁).symm
      (oddChainSite_ne_evenChainSite S (k₁ + 1) k₂)
      (oddChainSite_inj.not.mpr fun h ↦ hk (add_right_cancel h))
/-- Periodic wrap-around of the last even-bond exchange at $k = S - 1$. -/
theorem evenBondSwap_last (S : ℕ) [NeZero S] :
    spinExchangeOp (evenChainSite S ((S - 1 : ℕ) : ZMod S))
      (oddChainSite S (((S - 1 : ℕ) : ZMod S) + 1)) =
      spinExchangeOp ⟨2 * S - 1, by have := NeZero.pos S; omega⟩
        ⟨0, by have := NeZero.pos S; omega⟩ := by
  have hpos := NeZero.pos S
  have hz : (((S - 1 : ℕ) : ZMod S) + 1) = 0 := by
    have hc : (((S - 1 + 1 : ℕ) : ZMod S)) = (S : ZMod S) := congr_arg Nat.cast (by omega)
    simpa [Nat.cast_add, ZMod.natCast_self] using hc
  congr 1
  · ext; simp [ZMod.val_natCast_of_lt (by omega : S - 1 < S)]; omega
  · ext; simp [hz]

private lemma list_prod_swap_fix {α ι : Type*} [DecidableEq α] {l : List ι} {a b : ι → α} {x : α}
    (hxa : ∀ m ∈ l, x ≠ a m) (hxb : ∀ m ∈ l, x ≠ b m) :
    (l.map fun m ↦ Equiv.swap (a m) (b m)).prod x = x := by
  induction l with
  | nil => rfl
  | cons p s ih =>
    rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply,
      ih (fun m hm ↦ hxa m (List.mem_cons_of_mem p hm))
        (fun m hm ↦ hxb m (List.mem_cons_of_mem p hm)),
      Equiv.swap_apply_of_ne_of_ne (hxa p List.mem_cons_self) (hxb p List.mem_cons_self)]

private lemma list_prod_disjoint_swap_left {α ι : Type*} [DecidableEq α] {l : List ι}
    (hl : l.Nodup) {a b : ι → α} (ha : Function.Injective a) (hb : Function.Injective b)
    (hab : ∀ k k', a k ≠ b k') {k : ι} (hk : k ∈ l) :
    (l.map fun m ↦ Equiv.swap (a m) (b m)).prod (a k) = b k := by
  induction l with
  | nil => cases hk
  | cons p s ih =>
    rw [List.nodup_cons] at hl; rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]
    rcases List.mem_cons.mp hk with rfl | hks
    · rw [list_prod_swap_fix (fun m hm h ↦ hl.1 (by rwa [ha h])) (fun m _ ↦ hab k m),
        Equiv.swap_apply_left]
    · rw [ih hl.2 hks, Equiv.swap_apply_of_ne_of_ne (hab p k).symm
        (fun h ↦ hl.1 (by rwa [← hb h]))]

private lemma sitePermOp_eq_prod_of_swaps (S : ℕ) [NeZero S] (σ : Equiv.Perm (Fin (2 * S)))
    (a b : ZMod S → Fin (2 * S)) (ha : Function.Injective a) (hb : Function.Injective b)
    (hab : ∀ z z', a z ≠ b z') (hσa : ∀ z, σ (a z) = b z) (hσb : ∀ z, σ (b z) = a z)
    (hsurj : ∀ i, (∃ z, i = a z) ∨ (∃ z, i = b z)) :
    sitePermOp σ = (List.ofFn fun k : Fin S ↦
      spinExchangeOp (a (k.val : ZMod S)) (b (k.val : ZMod S))).prod := by
  have hfin : Function.Injective (fun k : Fin S ↦ (k.val : ZMod S)) := fun k₁ k₂ h ↦ by
    ext; simpa [ZMod.val_natCast_of_lt k₁.isLt, ZMod.val_natCast_of_lt k₂.isLt] using
      congr_arg ZMod.val h
  have hperm : σ = ((List.finRange S).map fun k : Fin S ↦
      Equiv.swap (a (k.val : ZMod S)) (b (k.val : ZMod S))).prod := Equiv.ext fun i ↦ by
    rcases hsurj i with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · let kf : Fin S := ⟨z.val, ZMod.val_lt z⟩
      simpa [kf, ZMod.natCast_zmod_val, hσa] using (list_prod_disjoint_swap_left
        (List.nodup_finRange S) (ha.comp hfin) (hb.comp hfin) (fun _ _ ↦ hab _ _)
        (List.mem_finRange kf)).symm
    · let kf : Fin S := ⟨z.val, ZMod.val_lt z⟩
      simpa [kf, ZMod.natCast_zmod_val, hσb, Equiv.swap_comm] using (list_prod_disjoint_swap_left
        (List.nodup_finRange S) (hb.comp hfin) (ha.comp hfin) (fun _ _ ↦ (hab _ _).symm)
        (List.mem_finRange kf)).symm
  rw [hperm, ← sitePermMonoidHom_apply, map_list_prod, List.map_map, List.ofFn_eq_map]; rfl

/-- `sitePermOp (oddBondPerm S)` equals the ordered product of the commuting odd-bond exchanges. -/
theorem sitePermOp_oddBondPerm_eq_prod (S : ℕ) [NeZero S] :
    sitePermOp (oddBondPerm S) = (List.ofFn fun k : Fin S ↦
      spinExchangeOp (oddChainSite S (k.val : ZMod S)) (evenChainSite S (k.val : ZMod S))).prod :=
  sitePermOp_eq_prod_of_swaps S (oddBondPerm S) (oddChainSite S) (evenChainSite S)
    (oddChainSite_injective S) (evenChainSite_injective S) (oddChainSite_ne_evenChainSite S)
    (oddBondPerm_oddChainSite S) (oddBondPerm_evenChainSite S) (eq_oddChainSite_or_evenChainSite S)

/-- `sitePermOp (evenBondPerm S)` equals the ordered product of the commuting even-bond exchanges.
-/
theorem sitePermOp_evenBondPerm_eq_prod (S : ℕ) [NeZero S] :
    sitePermOp (evenBondPerm S) = (List.ofFn fun k : Fin S ↦
      spinExchangeOp (evenChainSite S (k.val : ZMod S))
        (oddChainSite S ((k.val : ZMod S) + 1))).prod :=
  sitePermOp_eq_prod_of_swaps S (evenBondPerm S) (evenChainSite S)
    (fun z ↦ oddChainSite S (z + 1)) (evenChainSite_injective S)
    ((oddChainSite_injective S).comp (add_left_injective 1))
    (fun z z' ↦ (oddChainSite_ne_evenChainSite S _ z).symm) (evenBondPerm_evenChainSite S)
    (fun z ↦ by simp) fun i ↦ (eq_oddChainSite_or_evenChainSite S i).symm.imp id
      fun ⟨z, hz⟩ ↦ ⟨z - 1, by simpa [sub_add_cancel] using hz⟩

/-- One-step staggered site permutation `oddBondPerm S * evenBondPerm S` of the $2S$-site chain. -/
def chainEvolutionPerm (S : ℕ) [NeZero S] : Equiv.Perm (Fin (2 * S)) :=
  oddBondPerm S * evenBondPerm S
/-- One-step unitary evolution operator $\hat U$ of the periodic $2S$-site Ising spin chain. -/
def chainEvolutionOp (S : ℕ) [NeZero S] : QubitSpace (2 * S) →ₗ[ℂ] QubitSpace (2 * S) :=
  sitePermOp (oddBondPerm S) * sitePermOp (evenBondPerm S)
/-- Staggered product formula for $\hat U$. -/
theorem chainEvolutionOp_eq_prod_spinExchangeOp (S : ℕ) [NeZero S] :
    chainEvolutionOp S =
      (List.ofFn fun k : Fin S ↦
        spinExchangeOp (oddChainSite S (k.val : ZMod S)) (evenChainSite S (k.val : ZMod S))).prod *
      (List.ofFn fun k' : Fin S ↦ spinExchangeOp (evenChainSite S (k'.val : ZMod S))
        (oddChainSite S ((k'.val : ZMod S) + 1))).prod := by
  rw [chainEvolutionOp, sitePermOp_oddBondPerm_eq_prod, sitePermOp_evenBondPerm_eq_prod]

/-- Deterministic one-step configuration update of $x : \mathrm{Fin}(2S) \to \mathrm{Bool}$. -/
def chainUpdateConfig (S : ℕ) [NeZero S] (x : Fin (2 * S) → Bool) : Fin (2 * S) → Bool :=
  (x ∘ evenBondPerm S) ∘ oddBondPerm S
/-- Action of $\hat U$ on ontological basis kets. -/
@[simp] theorem chainEvolutionOp_ket (S : ℕ) [NeZero S] (x : Fin (2 * S) → Bool) :
    chainEvolutionOp S (ket x) = ket (chainUpdateConfig S x) := by
  rw [chainEvolutionOp, mul_apply_eq_comp, sitePermOp_ket, evenBondPerm_symm, sitePermOp_ket,
    oddBondPerm_symm, chainUpdateConfig]
/-- Left-moving odd sublattice update: odd site $k$ receives the spin from odd site $k + 1$. -/
@[simp] theorem chainUpdateConfig_oddChainSite (S : ℕ) [NeZero S] (x : Fin (2 * S) → Bool)
    (k : ZMod S) : chainUpdateConfig S x (oddChainSite S k) = x (oddChainSite S (k + 1)) := by
  simp [chainUpdateConfig]
/-- Right-moving even sublattice update: even site $k$ receives the spin from even site $k - 1$. -/
@[simp] theorem chainUpdateConfig_evenChainSite (S : ℕ) [NeZero S] (x : Fin (2 * S) → Bool)
    (k : ZMod S) : chainUpdateConfig S x (evenChainSite S k) = x (evenChainSite S (k - 1)) := by
  simp [chainUpdateConfig]
/-- Action of $(\hat U)^l$ on ontological basis kets. -/
theorem chainEvolutionOp_pow_ket (S : ℕ) [NeZero S] (l : ℕ) (x : Fin (2 * S) → Bool) :
    ((chainEvolutionOp S) ^ l) (ket x) = ket ((chainUpdateConfig S)^[l] x) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, chainEvolutionOp_ket, Function.iterate_succ_apply']
/-- Exact $l$-step left-moving evolution on the odd sublattice. -/
theorem iterate_chainUpdateConfig_oddChainSite (S : ℕ) [NeZero S] (l : ℕ)
    (x : Fin (2 * S) → Bool) (k : ZMod S) :
    ((chainUpdateConfig S)^[l] x) (oddChainSite S k) = x (oddChainSite S (k + l)) := by
  induction l generalizing k with
  | zero => simp
  | succ l ih => rw [Function.iterate_succ_apply', chainUpdateConfig_oddChainSite, ih,
      Nat.cast_add, Nat.cast_one, add_assoc, add_comm 1 (l : ZMod S)]
/-- Exact $l$-step right-moving evolution on the even sublattice. -/
theorem iterate_chainUpdateConfig_evenChainSite (S : ℕ) [NeZero S] (l : ℕ)
    (x : Fin (2 * S) → Bool) (k : ZMod S) :
    ((chainUpdateConfig S)^[l] x) (evenChainSite S k) = x (evenChainSite S (k - l)) := by
  induction l generalizing k with
  | zero => simp
  | succ l ih => rw [Function.iterate_succ_apply', chainUpdateConfig_evenChainSite, ih,
      Nat.cast_add, Nat.cast_one, sub_sub, add_comm 1 (l : ZMod S)]

/-- Exact $S$-step periodicity of `chainUpdateConfig S`. -/
theorem iterate_chainUpdateConfig_self (S : ℕ) [NeZero S] (x : Fin (2 * S) → Bool) :
    (chainUpdateConfig S)^[S] x = x := by
  ext i; rcases eq_oddChainSite_or_evenChainSite S i with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [iterate_chainUpdateConfig_oddChainSite, ZMod.natCast_self, add_zero]
  · rw [iterate_chainUpdateConfig_evenChainSite, ZMod.natCast_self, sub_zero]
/-- Exact $S$-step periodicity of `chainEvolutionPerm S`. -/
theorem chainEvolutionPerm_pow_self (S : ℕ) [NeZero S] : (chainEvolutionPerm S) ^ S = 1 := by
  have hodd : ∀ (l : ℕ) (k : ZMod S),
      ((chainEvolutionPerm S) ^ l) (oddChainSite S k) = oddChainSite S (k - l) := fun l ↦ by
    induction l with | zero => simp | succ l ih => intro k; rw [pow_succ', Equiv.Perm.mul_apply,
      ih, chainEvolutionPerm, Equiv.Perm.mul_apply, evenBondPerm_oddChainSite,
      oddBondPerm_evenChainSite, Nat.cast_add, Nat.cast_one, sub_sub]
  have heven : ∀ (l : ℕ) (k : ZMod S),
      ((chainEvolutionPerm S) ^ l) (evenChainSite S k) = evenChainSite S (k + l) := fun l ↦ by
    induction l with | zero => simp | succ l ih => intro k; rw [pow_succ', Equiv.Perm.mul_apply,
      ih, chainEvolutionPerm, Equiv.Perm.mul_apply, evenBondPerm_evenChainSite,
      oddBondPerm_oddChainSite, Nat.cast_add, Nat.cast_one, add_assoc]
  ext i; rcases eq_oddChainSite_or_evenChainSite S i with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [hodd, ZMod.natCast_self, sub_zero, Equiv.Perm.one_apply]
  · rw [heven, ZMod.natCast_self, add_zero, Equiv.Perm.one_apply]
/-- Exact $S$-step periodicity of the evolution operator: $(\hat U)^S = 1$. -/
@[simp] theorem chainEvolutionOp_pow_self (S : ℕ) [NeZero S] : (chainEvolutionOp S) ^ S = 1 := by
  rw [chainEvolutionOp, ← sitePermOp_mul, ← chainEvolutionPerm, ← sitePermOp_pow,
    chainEvolutionPerm_pow_self, sitePermOp_one]

/-- Finite signal velocity on odd sites: flipping `oddChainSite S k` perturbs only `k - 1`. -/
theorem chainUpdateConfig_bitFlip_oddChainSite (S : ℕ) [NeZero S] (x : Fin (2 * S) → Bool)
    (k : ZMod S) : chainUpdateConfig S (bitFlip (oddChainSite S k) x) =
      bitFlip (oddChainSite S (k - 1)) (chainUpdateConfig S x) := by
  ext i; rcases eq_oddChainSite_or_evenChainSite S i with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · simp [bitFlip_eval, eq_sub_iff_add_eq]
  · rw [chainUpdateConfig_evenChainSite, bitFlip_ne _ (oddChainSite_ne_evenChainSite S k _).symm,
      bitFlip_ne _ (oddChainSite_ne_evenChainSite S (k - 1) m).symm,
      chainUpdateConfig_evenChainSite]
/-- Finite signal velocity on even sites: flipping `evenChainSite S k` perturbs only `k + 1`. -/
theorem chainUpdateConfig_bitFlip_evenChainSite (S : ℕ) [NeZero S] (x : Fin (2 * S) → Bool)
    (k : ZMod S) : chainUpdateConfig S (bitFlip (evenChainSite S k) x) =
      bitFlip (evenChainSite S (k + 1)) (chainUpdateConfig S x) := by
  ext i; rcases eq_oddChainSite_or_evenChainSite S i with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [chainUpdateConfig_oddChainSite, bitFlip_ne _ (oddChainSite_ne_evenChainSite S _ k),
      bitFlip_ne _ (oddChainSite_ne_evenChainSite S m (k + 1)), chainUpdateConfig_oddChainSite]
  · simp [bitFlip_eval, sub_eq_iff_eq_add]

/-- Total spin-up (`false`, $s_k = +1$) count on the odd (left-moving) sublattice. -/
def oddSpinUpCount (S : ℕ) [NeZero S] (x : Fin (2 * S) → Bool) : ℕ :=
  (Finset.univ.filter fun k : ZMod S ↦ x (oddChainSite S k) = false).card
/-- Total spin-up (`false`, $s_k = +1$) count on the even (right-moving) sublattice. -/
def evenSpinUpCount (S : ℕ) [NeZero S] (x : Fin (2 * S) → Bool) : ℕ :=
  (Finset.univ.filter fun k : ZMod S ↦ x (evenChainSite S k) = false).card
/-- Conservation of odd-sublattice spin-up count under `chainUpdateConfig S`. -/
@[simp] theorem oddSpinUpCount_chainUpdateConfig (S : ℕ) [NeZero S] (x : Fin (2 * S) → Bool) :
    oddSpinUpCount S (chainUpdateConfig S x) = oddSpinUpCount S x :=
  Finset.card_bij (fun k _ ↦ k + 1) (fun _ hk ↦ by simpa using hk)
    (fun _ _ _ _ h ↦ add_right_cancel h)
    (fun k hk ↦ ⟨k - 1, by simpa [sub_add_cancel] using hk, sub_add_cancel k 1⟩)
/-- Conservation of even-sublattice spin-up count under `chainUpdateConfig S`. -/
@[simp] theorem evenSpinUpCount_chainUpdateConfig (S : ℕ) [NeZero S] (x : Fin (2 * S) → Bool) :
    evenSpinUpCount S (chainUpdateConfig S x) = evenSpinUpCount S x :=
  Finset.card_bij (fun k _ ↦ k - 1) (fun _ hk ↦ by simpa using hk)
    (fun _ _ _ _ h ↦ sub_left_inj.mp h)
    (fun k hk ↦ ⟨k + 1, by simpa [add_sub_cancel_right] using hk, add_sub_cancel_right k 1⟩)

end PeriodicChainAndEvolution

/-! ### Occupation Numbers, Block Variables, and Sharp `Odd S` Invertibility -/

section OccupationAndBlockVariables

/-- Binary occupation number $n = (s + 1)/2 \in \{0, 1\}$. -/
noncomputable def occupationNumber (b : Bool) : ℝ := (bitSpin b + 1) / 2
@[simp, grind =] lemma occupationNumber_false : occupationNumber false = 1 := by
  norm_num [occupationNumber]
@[simp, grind =] lemma occupationNumber_true : occupationNumber true = 0 := by
  norm_num [occupationNumber]
/-- Every site occupation number takes values in $\{0, 1\}$. -/
theorem occupationNumber_eq_zero_or_one (b : Bool) :
    occupationNumber b = 0 ∨ occupationNumber b = 1 := by cases b <;> simp

/-- Site occupation vector $i \mapsto n_i(x) \in \{0, 1\}^{2S}$ of a spin configuration $x$. -/
noncomputable def chainOccupation (S : ℕ) (x : Fin (2 * S) → Bool) (i : Fin (2 * S)) : ℝ :=
  occupationNumber (x i)
@[simp, grind =] lemma chainOccupation_apply (S : ℕ) (x : Fin (2 * S) → Bool) (i : Fin (2 * S)) :
    chainOccupation S x i = occupationNumber (x i) := by rfl

/-- Fermionic site number operator $\hat n(i) = \frac{1}{2}(Z_i + 1)$ on `QubitSpace n`. -/
noncomputable def chainNumberOp {n : ℕ} (i : Fin n) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  (1 / 2 : ℂ) • (pauliZOp i + 1)
@[simp, grind =] lemma chainNumberOp_apply {n : ℕ} (i : Fin n) (ψ : QubitSpace n)
    (x : Fin n → Bool) :
    (chainNumberOp i ψ).ofLp x = (occupationNumber (x i) : ℂ) * ψ.ofLp x := by
  simp only [chainNumberOp, LinearMap.smul_apply, LinearMap.add_apply, one_apply_eq_self,
    PiLp.smul_apply, PiLp.add_apply, pauliZOp_apply, occupationNumber, smul_eq_mul]
  push_cast; ring
/-- Computational-basis states $|x\rangle$ are eigenstates of `chainNumberOp i`. -/
@[simp] theorem chainNumberOp_ket {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    chainNumberOp i (ket x) = (occupationNumber (x i) : ℂ) • ket x := by
  ext y; simp only [chainNumberOp_apply, PiLp.smul_apply, ket_apply, smul_eq_mul]
  split_ifs with hyx
  · subst hyx; rfl
  · simp

private lemma val_periodicChainSite_two_mul_add (S : ℕ) [NeZero S] (k : ZMod S) (b : ℕ)
    (hb : b < 2) : (periodicChainSite S (((2 * k.val + b : ℕ) : ℤ) + 2)).val =
      2 * (k + 1).val + b := by
  have hklt := ZMod.val_lt k; rw [val_periodicChainSite]
  by_cases hlast : k.val + 1 = S
  · have hz : k + 1 = 0 := by
      have hcast : ((k.val + 1 : ℕ) : ZMod S) = (S : ZMod S) := congr_arg Nat.cast hlast
      simpa [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self] using hcast
    have hmod : (((2 * k.val + b : ℕ) : ℤ) + 2) % (2 * S : ℤ) = (b : ℤ) := by
      rw [show ((2 * k.val + b : ℕ) : ℤ) + 2 = (b : ℤ) + 2 * S by omega, Int.add_emod_right]
      exact @Int.emod_eq_of_lt (b : ℤ) (2 * S) (by omega) (by omega)
    rw [hz, ZMod.val_zero, mul_zero, zero_add, hmod, Int.toNat_natCast]
  · have hk1 : (k + 1).val = k.val + 1 := by
      have hc : k + 1 = ((k.val + 1 : ℕ) : ZMod S) := by
        rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
      rw [hc, ZMod.val_natCast_of_lt (by omega)]
    have hmod : (((2 * k.val + b : ℕ) : ℤ) + 2) % (2 * S : ℤ) =
        ((2 * (k.val + 1) + b : ℕ) : ℤ) := by
      rw [show ((2 * k.val + b : ℕ) : ℤ) + 2 = ((2 * (k.val + 1) + b : ℕ) : ℤ) by omega]
      exact @Int.emod_eq_of_lt ((2 * (k.val + 1) + b : ℕ) : ℤ) (2 * S) (by omega) (by omega)
    rw [hk1, hmod, Int.toNat_natCast]

/-- Linear block transformation $\tilde n_i = n_i + n_{i+2 \bmod 2S}$ on the $2S$-site chain. -/
def blockTransform (S : ℕ) [NeZero S] : (Fin (2 * S) → ℝ) →ₗ[ℝ] (Fin (2 * S) → ℝ) where
  toFun n i := n i + n (periodicChainSite S ((i.val : ℤ) + 2))
  map_add' u v := by ext i; simp [add_add_add_comm]
  map_smul' c u := by ext i; simp [mul_add]
@[simp, grind =] lemma blockTransform_apply (S : ℕ) [NeZero S] (n : Fin (2 * S) → ℝ)
    (i : Fin (2 * S)) : blockTransform S n i = n i + n (periodicChainSite S ((i.val : ℤ) + 2)) :=
  by rfl
/-- Odd-sublattice formula for `blockTransform S`: $\tilde n_{2k-1} = n_{2k-1} + n_{2k+1}$. -/
theorem blockTransform_oddChainSite (S : ℕ) [NeZero S] (n : Fin (2 * S) → ℝ) (k : ZMod S) :
    blockTransform S n (oddChainSite S k) =
      n (oddChainSite S k) + n (oddChainSite S (k + 1)) := by
  rw [blockTransform_apply]; congr 2; ext
  simpa using val_periodicChainSite_two_mul_add S k 0 (by decide)
/-- Even-sublattice formula for `blockTransform S`: $\tilde n_{2k} = n_{2k} + n_{2k+2}$. -/
theorem blockTransform_evenChainSite (S : ℕ) [NeZero S] (n : Fin (2 * S) → ℝ) (k : ZMod S) :
    blockTransform S n (evenChainSite S k) =
      n (evenChainSite S k) + n (evenChainSite S (k + 1)) := by
  rw [blockTransform_apply]; congr 2; ext
  exact val_periodicChainSite_two_mul_add S k 1 (by decide)

/-- The $r$-fold iterated block operator $\tilde n^{(r)} = (\mathrm{blockTransform}\,S)^r$. -/
def iteratedBlock (S : ℕ) [NeZero S] (r : ℕ) : (Fin (2 * S) → ℝ) →ₗ[ℝ] (Fin (2 * S) → ℝ) :=
  (blockTransform S) ^ r
@[simp] lemma iteratedBlock_zero (S : ℕ) [NeZero S] : iteratedBlock S 0 = 1 := by rfl
lemma iteratedBlock_succ (S : ℕ) [NeZero S] (r : ℕ) (n : Fin (2 * S) → ℝ) :
    iteratedBlock S (r + 1) n = blockTransform S (iteratedBlock S r n) := by
  rw [iteratedBlock, pow_succ', mul_apply_eq_comp, ← iteratedBlock]

/-- Every $r$-fold block variable of `chainOccupation S x` is an integer in $[0, 2^r]$. -/
theorem exists_nat_le_two_pow_iteratedBlock (S : ℕ) [NeZero S] (r : ℕ)
    (x : Fin (2 * S) → Bool) (i : Fin (2 * S)) :
    ∃ m : ℕ, m ≤ 2 ^ r ∧ iteratedBlock S r (chainOccupation S x) i = (m : ℝ) := by
  induction r generalizing i with
  | zero => cases hxi : x i
            · exact ⟨1, by simp, by simp [hxi]⟩
            · exact ⟨0, by simp, by simp [hxi]⟩
  | succ r ih =>
    obtain ⟨m₁, hm₁, heq₁⟩ := ih i
    obtain ⟨m₂, hm₂, heq₂⟩ := ih (periodicChainSite S ((i.val : ℤ) + 2))
    exact ⟨m₁ + m₂, by rw [pow_succ]; omega,
      by rw [iteratedBlock_succ, blockTransform_apply, heq₁, heq₂, Nat.cast_add]⟩
@[simp] theorem iteratedBlock_chainOccupation_true (S : ℕ) [NeZero S] (r : ℕ) (i : Fin (2 * S)) :
    iteratedBlock S r (chainOccupation S (fun _ ↦ true)) i = 0 := by
  have hzero : chainOccupation S (fun _ ↦ true) = 0 := by ext j; simp
  rw [hzero, map_zero, Pi.zero_apply]
@[simp] theorem iteratedBlock_chainOccupation_false (S : ℕ) [NeZero S] (r : ℕ) (i : Fin (2 * S)) :
    iteratedBlock S r (chainOccupation S (fun _ ↦ false)) i = (2 : ℝ) ^ r := by
  induction r generalizing i with
  | zero => simp
  | succ r ih => rw [iteratedBlock_succ, blockTransform_apply, ih, ih, pow_succ]; ring

/-- Chiral left-moving transport of $r$-fold block variables on odd sites under $\hat U$. -/
theorem iteratedBlock_chainUpdateConfig_oddChainSite (S : ℕ) [NeZero S] (r : ℕ)
    (x : Fin (2 * S) → Bool) (k : ZMod S) :
    iteratedBlock S r (chainOccupation S (chainUpdateConfig S x)) (oddChainSite S k) =
      iteratedBlock S r (chainOccupation S x) (oddChainSite S (k + 1)) := by
  induction r generalizing k with
  | zero => simp [one_apply_eq_self]
  | succ r ih =>
    rw [iteratedBlock_succ, blockTransform_oddChainSite, ih k, ih (k + 1), iteratedBlock_succ,
      blockTransform_oddChainSite]
/-- Chiral right-moving transport of $r$-fold block variables on even sites under $\hat U$. -/
theorem iteratedBlock_chainUpdateConfig_evenChainSite (S : ℕ) [NeZero S] (r : ℕ)
    (x : Fin (2 * S) → Bool) (k : ZMod S) :
    iteratedBlock S r (chainOccupation S (chainUpdateConfig S x)) (evenChainSite S k) =
      iteratedBlock S r (chainOccupation S x) (evenChainSite S (k - 1)) := by
  induction r generalizing k with
  | zero => simp [one_apply_eq_self]
  | succ r ih =>
    rw [iteratedBlock_succ, blockTransform_evenChainSite, ih k, ih (k + 1), iteratedBlock_succ,
      blockTransform_evenChainSite, add_sub_cancel_right, sub_add_cancel]

private def chainSplitLinearEquiv (S : ℕ) [NeZero S] :
    (Fin (2 * S) → ℝ) ≃ₗ[ℝ] (Fin S → ℝ) × (Fin S → ℝ) where
  toFun n :=
    (fun k ↦ n (oddChainSite S (k.val : ZMod S)), fun k ↦ n (evenChainSite S (k.val : ZMod S)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun uv i := if i.val % 2 = 0 then uv.1 ⟨i.val / 2, by have := i.isLt; omega⟩
    else uv.2 ⟨i.val / 2, by have := i.isLt; omega⟩
  left_inv n := by
    ext i; rcases eq_oddChainSite_or_evenChainSite S i with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · simp
    · simp [Nat.mul_add_div]
  right_inv uv := by
    rcases uv with ⟨u, v⟩; ext k <;> simp [ZMod.val_natCast_of_lt k.isLt, Nat.mul_add_div]

private lemma finRotate_val_cast_zmod (S : ℕ) [NeZero S] (k : Fin S) :
    ((finRotate S k).val : ZMod S) = (k.val : ZMod S) + 1 := by
  cases S with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    by_cases hlast : k = Fin.last m
    · subst hlast; rw [finRotate_last, Fin.val_zero, Fin.val_last, Nat.cast_zero]
      have hm : (m : ZMod (m + 1)) + 1 = ((m + 1 : ℕ) : ZMod (m + 1)) := by push_cast; rfl
      rw [hm, ZMod.natCast_self]
    · rw [coe_finRotate_of_ne_last hlast, Nat.cast_add, Nat.cast_one]

private lemma chainSplit_blockTransform (S : ℕ) [NeZero S] (n : Fin (2 * S) → ℝ) :
    chainSplitLinearEquiv S (blockTransform S n) =
      ((2 : ℝ) • LinearMap.cyclicMidpointMap ℝ ℝ S (chainSplitLinearEquiv S n).1,
        (2 : ℝ) • LinearMap.cyclicMidpointMap ℝ ℝ S (chainSplitLinearEquiv S n).2) := by
  ext k <;> simp only [chainSplitLinearEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    blockTransform_oddChainSite, blockTransform_evenChainSite, Pi.smul_apply,
    LinearMap.cyclicMidpointMap_apply, finRotate_val_cast_zmod, smul_smul, mul_invOf_self, one_smul]

/-- Explicit $\mathbb{R}$-linear equivalence realizing `blockTransform S` when `Odd S`, constructed
from two copies of `2 • LinearMap.cyclicMidpointEquiv ℝ ℝ hS`. -/
noncomputable def blockTransformEquiv {S : ℕ} [NeZero S] (hS : Odd S) :
    (Fin (2 * S) → ℝ) ≃ₗ[ℝ] (Fin (2 * S) → ℝ) :=
  let subInv : (Fin S → ℝ) →ₗ[ℝ] (Fin S → ℝ) := (⅟(2 : ℝ)) • LinearMap.alternatingCyclicSum ℝ ℝ S
  let invMap : (Fin (2 * S) → ℝ) →ₗ[ℝ] (Fin (2 * S) → ℝ) :=
    (chainSplitLinearEquiv S).symm.toLinearMap.comp
      ((subInv.prodMap subInv).comp (chainSplitLinearEquiv S).toLinearMap)
  LinearEquiv.ofLinearMap (blockTransform S) invMap
    (LinearMap.ext fun n ↦ (chainSplitLinearEquiv S).injective <| by
      rw [LinearMap.comp_apply, LinearMap.id_apply, chainSplit_blockTransform]
      simp only [invMap, subInv, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.apply_symm_apply, LinearMap.prodMap_apply, LinearMap.smul_apply, map_smul]
      have hr := LinearMap.congr_fun (LinearMap.cyclicMidpointMap_comp_alternatingCyclicSum ℝ ℝ hS)
      ext k <;> simpa [smul_smul, mul_invOf_self] using congr_fun (hr _) k)
    (LinearMap.ext fun n ↦ (chainSplitLinearEquiv S).injective <| by
      simp only [invMap, subInv, LinearMap.comp_apply, LinearMap.id_apply,
        LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, chainSplit_blockTransform,
        LinearMap.prodMap_apply, LinearMap.smul_apply, map_smul]
      have hl := LinearMap.congr_fun (LinearMap.alternatingCyclicSum_comp_cyclicMidpointMap ℝ ℝ hS)
      ext k <;> simpa [smul_smul, invOf_mul_self] using congr_fun (hl _) k)
@[simp] lemma blockTransformEquiv_apply {S : ℕ} [NeZero S] (hS : Odd S) (n : Fin (2 * S) → ℝ)
    (i : Fin (2 * S)) : blockTransformEquiv hS n i = blockTransform S n i := by rfl

/-- **Sharp Parity Characterization of Block-Variable Invertibility**: on a periodic $2S$-site chain
(`[NeZero S]`), `blockTransform S` is bijective if and only if `Odd S`. -/
theorem blockTransform_bijective_iff (S : ℕ) [NeZero S] :
    Function.Bijective (blockTransform S) ↔ Odd S := by
  refine ⟨fun hbij ↦ ?_, fun hOdd ↦ (blockTransformEquiv hOdd).bijective⟩
  rcases Nat.even_or_odd S with hEven | hOdd
  · exfalso
    let w : Fin S → ℝ := LinearMap.alternatingConstMap ℝ ℝ S 1
    have hw_ker : w ∈ LinearMap.ker (LinearMap.cyclicMidpointMap ℝ ℝ S) := by
      rw [LinearMap.ker_cyclicMidpointMap_of_even ℝ ℝ hEven]; exact ⟨1, rfl⟩
    let v : Fin (2 * S) → ℝ := (chainSplitLinearEquiv S).symm (w, 0)
    have hv0 : blockTransform S v = 0 := (chainSplitLinearEquiv S).injective <| by
      rw [chainSplit_blockTransform, map_zero]
      simp only [v, LinearEquiv.apply_symm_apply, LinearMap.mem_ker.mp hw_ker, smul_zero, map_zero]
      rfl
    have hv_eq : v = 0 := hbij.1 (by rw [hv0, map_zero])
    have hw0 : w ⟨0, NeZero.pos S⟩ = 0 := by
      simpa [v] using congr_arg (fun u ↦ (chainSplitLinearEquiv S u).1 ⟨0, NeZero.pos S⟩) hv_eq
    simp [w] at hw0
  · exact hOdd

/-- Concrete $S = 2$ ($2S = 4$ spins) counterexample on binary occupation vectors: distinct spin
configurations `![false, true, true, true]` and `![true, true, false, true]` (occupation vectors
`(1, 0, 0, 0)` and `(0, 0, 1, 0)`) both map to `(1, 0, 1, 0)` under `blockTransform 2`. -/
theorem exists_ne_blockTransform_chainOccupation_two :
    ∃ x₁ x₂ : Fin (2 * 2) → Bool,
      x₁ ≠ x₂ ∧
        blockTransform 2 (chainOccupation 2 x₁) = blockTransform 2 (chainOccupation 2 x₂) := by
  refine ⟨![false, true, true, true], ![true, true, false, true],
    fun h ↦ by simpa using congr_fun h 0, ?_⟩
  ext i; fin_cases i <;>
    norm_num [blockTransform, periodicChainSite, chainOccupation, occupationNumber]

end OccupationAndBlockVariables

end Papers.arxiv_2504_06883
