module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadav Kohen, "A Linear Representation for
   Constant Term Sequences mod $p^a$ with Applications to Uniform Recurrence", arXiv:2503.21988,
   https://arxiv.org/abs/2503.21988. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.Lie.WeylMultiplicity
public import Papers.arxiv_2503_21988.PrimePowerDichotomy

/-!
# Application to Sequential Tensor Powers of Semisimple Lie Algebra Representations

This module formalizes Section 6 of *A Linear Representation for Constant Term Sequences mod $p^a$
with Applications to Uniform Recurrence*:

1. **Weyl-group unit scaling (`isotypicMultiplicity_tensorPower_mod_prime_pow_eq`)**: for any
   finite-dimensional Lie algebra `L` with nondegenerate Killing form over an algebraically closed
   characteristic-zero field `K`, Cartan subalgebra `H`, base `b`, representation `V` with
   formal character `P = LieAlgebra.formalCharacterToLaurent b V`, dominant integral weight `lam`,
   and prime `p` not dividing `|W|`, the tensor-power isotypic multiplicity
   `a_{lam, n} = [V^{\otimes n} : L(lam)]` satisfies
   `a_{lam, n} ≡ |W|⁻¹ · ct[P^n Q_lam] (mod p^a)` for all `a ≥ 1`.
2. **Simultaneous prime-power dichotomy (`lieTensorPower_multiplicity_mod_prime_pow_dichotomy`)**:
   for every prime `p ∤ |W|`, either the sequences `(a_{lam, n} mod p^a)_{n ∈ ℕ}` are
   simultaneously linearly recurrent for all `a ≥ 1` and all dominant integral weights `lam`, or
   else all of those sequences simultaneously have `0` with asymptotic natural density `1`.
3. **Repaired finite check-bound biconditional
   (`lieTensorPower_multiplicity_mod_prime_pow_linearlyRecurrent_iff`)**:
   when at least one `(a, lam)` sequence is not identically zero modulo `p^a`, simultaneous
   linear recurrence holds if and only if `p ∤ ct[P^n]` for all `n < B_{P, p}`.
4. **Compiling witnesses and erratum disproofs on `sl₂(AlgebraicClosure ℚ)`**:
   - `slTwo_erratum_checkBound_sign_discrepancy`: at `p = 3` (`3 ∤ |W| = 2`) and `V = Sl2Std _ 1`,
     `n₀ = 1 < B_{P, 3}` satisfies `3 ∣ ct[P^1]`, yet `[V^{\otimes n} : L(0)] mod 3` is not
     linearly recurrent, demonstrating the omitted negation in the final sentence of Section 6.
   - `slTwo_erratum_weylGroup_divisibility_discrepancy`: at `p = 2` (`2 ∣ |W| = 2`) and
     `V = Trivial ⊕ Sl2Std _ 1` (`P = 1 + z + z⁻¹`), `2 ∤ ct[P^n]` for all `n` and
     `ct[P^n Q_0] = 2 · [V^{\otimes n} : L(0)] ≡ 0 (mod 2)` identically, whereas the true
     multiplicity sequence `[V^{\otimes n} : L(0)]` satisfies `[V^{\otimes 0} : L(0)] = 1` and
     `[V^{\otimes 2} : L(0)] = 2 ≡ 0 (mod 2)`, demonstrating why `p ∤ |W|` is required when
     lifting constant-term congruences from `|W| · a_{lam, n} = ct[P^n Q_lam]`.

## Main declarations

* `ConstantTermSeq.weylMultiplicityKernelLaurent`: the auxiliary Laurent polynomial
  `Q_lam = inv(ch L(lam)) * (Δ₀ * inv(Δ₀))`.
* `ConstantTermSeq.isotypicMultiplicity_tensorPower_mod_prime_pow_eq`:
  exact mod-$p^a$ relation between `[V^{\otimes n} : L(lam)]` and `ct[P^n Q_lam]` when `p ∤ |W|`.
* `ConstantTermSeq.lieTensorPower_multiplicity_mod_prime_pow_linearlyRecurrent_of_forall_not_dvd`,
  `ConstantTermSeq.lieTensorPower_multiplicity_mod_prime_pow_density_one`,
  `ConstantTermSeq.lieTensorPower_multiplicity_mod_prime_pow_dichotomy`,
  `ConstantTermSeq.lieTensorPower_multiplicity_mod_prime_pow_linearlyRecurrent_iff`.
* `ConstantTermSeq.slTwo_erratum_checkBound_sign_discrepancy`,
  `ConstantTermSeq.slTwo_erratum_weylGroup_divisibility_discrepancy`.

## Source correspondence

`LinRepForConstantTerms.tex` (Section 6, lines 383–390):
- Weyl-group constant-term relation $C \cdot a_{W, n} = \mathrm{ct}[P^n Q]$:
  `ConstantTermSeq.weylMultiplicityKernelLaurent`,
  `ConstantTermSeq.isotypicMultiplicity_tensorPower_mod_prime_pow_eq`.
- Section 6 Theorem:
  `ConstantTermSeq.lieTensorPower_multiplicity_mod_prime_pow_linearlyRecurrent_of_forall_not_dvd`,
  `ConstantTermSeq.lieTensorPower_multiplicity_mod_prime_pow_density_one`,
  `ConstantTermSeq.lieTensorPower_multiplicity_mod_prime_pow_dichotomy`,
  `ConstantTermSeq.lieTensorPower_multiplicity_mod_prime_pow_linearlyRecurrent_iff`.

## Formalization Notes

- **Statement discrepancy in Section 6 Theorem (omitted negation in check-bound equivalence)**:
  the final sentence of the theorem in Section 6 states that the multiplicity sequences are
  linearly recurrent if and only if there exists $n_0 < B_{P,p}$ such that
  $p \mid \mathrm{ct}[P^{n_0}]$. Consistent with Theorems `\ref{main}` and `\ref{main_power}`,
  linear recurrence holds if and only if *no* such $n_0 < B_{P,p}$ exists (i.e.,
  $\forall n < B_{P,p},\; p \nmid \mathrm{ct}[P^n]$), when not all sequences vanish identically
  modulo $p^a$ (`ConstantTermSeq.slTwo_erratum_checkBound_sign_discrepancy`).
- **Statement discrepancy in Section 6 Theorem (Weyl-group order divisibility $p \mid |W|$)**:
  inferring congruence properties of $a_{i,n} \bmod p^a$ from
  $|W| \cdot a_{i,n} = \mathrm{ct}[P^n Q_i]$ requires $p \nmid |W|$. For
  $\mathfrak{g} = \mathfrak{sl}_2(\overline{\mathbb{Q}})$ ($|W| = 2$), $p = 2$, and
  $V = L(0) \oplus L(1)$ (formal character $P(z) = z + 1 + z^{-1}$),
  $\mathrm{ct}[P^n] = T_n$ (the central trinomial numbers) is odd for every $n \in \mathbb{N}$
  and $\mathrm{ct}[P^n Q_0] = 2 a_{0, n} \equiv 0 \pmod 2$ identically, while the true
  multiplicity $a_{0,n} = [V^{\otimes n} : L(0)]$ satisfies $a_{0, 0} = 1$ and
  $a_{0, 2} = 2 \equiv 0 \pmod 2$
  (`ConstantTermSeq.slTwo_erratum_weylGroup_divisibility_discrepancy`).
-/

@[expose] public section

open Filter ProbabilityTheory LieAlgebra
open scoped TensorProduct

namespace Papers.arxiv_2503_21988

namespace ConstantTermSeq

/-! ### 1. Weyl-Group Constant-Term Scaling and Simultaneous Prime-Power Dichotomy -/

section LieRepresentationTheory

universe u v w

variable {K : Type u} {L : Type v} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.IsKilling K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra]

/-- The auxiliary Laurent polynomial
$Q_\lambda = \mathrm{inv}(\mathrm{ch}_0(L(\lambda))) \cdot (\Delta_0 \cdot \mathrm{inv}(\Delta_0))$
such that $|W| \cdot [V^{\otimes n} : L(\lambda)] = \mathrm{ct}[P^n Q_\lambda]$. -/
noncomputable def weylMultiplicityKernelLaurent (b : (IsKilling.rootSystem H).Base)
    {lam : Module.Dual K H} (hlam : TauCeti.IsDominantIntegral b lam) :
    AddMonoidAlgebra ℤ (Fin (Fintype.card b.support) → ℤ) :=
  AddMonoidAlgebra.invertWeightAlgebra
      (LieAlgebra.irreducibleFormalCharacterToLaurent b ⟨lam, hlam⟩) *
    (LieAlgebra.weylDenominatorToLaurent b *
      AddMonoidAlgebra.invertWeightAlgebra (LieAlgebra.weylDenominatorToLaurent b))

/-- Definitional equality for `ConstantTermSeq.weylMultiplicityKernelLaurent`. -/
theorem weylMultiplicityKernelLaurent_def (b : (IsKilling.rootSystem H).Base)
    {lam : Module.Dual K H} (hlam : TauCeti.IsDominantIntegral b lam) :
    weylMultiplicityKernelLaurent b hlam =
      AddMonoidAlgebra.invertWeightAlgebra
          (LieAlgebra.irreducibleFormalCharacterToLaurent b ⟨lam, hlam⟩) *
        (LieAlgebra.weylDenominatorToLaurent b *
          AddMonoidAlgebra.invertWeightAlgebra (LieAlgebra.weylDenominatorToLaurent b)) :=
  rfl

/-- When prime `p` does not divide `|W|`, `[V^{\otimes n} : L(lam)] mod p^a` is a unit scalar
multiple of `ct[P^n Q_lam] mod p^a` for every `a ≥ 1`. -/
theorem isotypicMultiplicity_tensorPower_mod_prime_pow_eq (b : (IsKilling.rootSystem H).Base)
    (V : Type w) [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]
    [FiniteDimensional K V] {lam : Module.Dual K H} (hlam : TauCeti.IsDominantIntegral b lam)
    {p : ℕ} (hp : p.Prime) (hcop : ¬ p ∣ Nat.card (IsKilling.rootSystem H).weylGroup)
    (a : ℕ) :
    ∃ c : ZMod (p ^ a), IsUnit c ∧ ∀ n : ℕ,
      (LieModule.isotypicMultiplicity K L (LieModule.TensorPower K L V n)
        (TauCeti.irreducibleQuotient b lam) : ZMod (p ^ a)) =
      c * ((constantTerm (LieAlgebra.formalCharacterToLaurent b V ^ n *
        weylMultiplicityKernelLaurent b hlam) : ℤ) : ZMod (p ^ a)) := by
  let Wcard : ℕ := Nat.card (IsKilling.rootSystem H).weylGroup
  have hcop_pow : Nat.Coprime (p ^ a) Wcard := (hp.coprime_iff_not_dvd.mpr hcop).pow_left a
  have hunit : IsUnit (Wcard : ZMod (p ^ a)) :=
    (ZMod.isUnit_iff_coprime Wcard (p ^ a)).mpr hcop_pow.symm
  obtain ⟨u, hu⟩ := hunit
  refine ⟨((u⁻¹ : (ZMod (p ^ a))ˣ) : ZMod (p ^ a)), Units.isUnit u⁻¹, fun n ↦ ?_⟩
  have hid := LieAlgebra.card_weylGroup_mul_isotypicMultiplicity_tensorPower_eq_constantTerm
    b (V := V) n hlam
  have hmod : ((Wcard : ℤ) : ZMod (p ^ a)) *
      (LieModule.isotypicMultiplicity K L (LieModule.TensorPower K L V n)
        (TauCeti.irreducibleQuotient b lam) : ZMod (p ^ a)) =
      ((constantTerm (LieAlgebra.formalCharacterToLaurent b V ^ n *
        weylMultiplicityKernelLaurent b hlam) : ℤ) : ZMod (p ^ a)) := by
    have hcast := congrArg (Int.castRingHom (ZMod (p ^ a))) hid
    simpa [Wcard, weylMultiplicityKernelLaurent_def, constantTerm_def] using hcast
  have hu' : ((Wcard : ℤ) : ZMod (p ^ a)) = (u : ZMod (p ^ a)) := by
    simpa using hu.symm
  rw [hu'] at hmod
  calc
    (LieModule.isotypicMultiplicity K L (LieModule.TensorPower K L V n)
      (TauCeti.irreducibleQuotient b lam) : ZMod (p ^ a))
      = ((u⁻¹ : (ZMod (p ^ a))ˣ) : ZMod (p ^ a)) * ((u : ZMod (p ^ a)) *
          (LieModule.isotypicMultiplicity K L (LieModule.TensorPower K L V n)
            (TauCeti.irreducibleQuotient b lam) : ZMod (p ^ a))) := by
          rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    _ = ((u⁻¹ : (ZMod (p ^ a))ˣ) : ZMod (p ^ a)) *
          ((constantTerm (LieAlgebra.formalCharacterToLaurent b V ^ n *
            weylMultiplicityKernelLaurent b hlam) : ℤ) : ZMod (p ^ a)) := by
          rw [hmod]

/-- **Section 6 Theorem (linear recurrence branch)**: if `p` is prime with `p ∤ |W|` and
`p ∤ ct[P^n]` for all `n : ℕ`, then for every `a ≥ 1` and every dominant integral weight `lam`,
`([V^{\otimes n} : L(lam)] mod p^a)_{n ∈ ℕ}` is simultaneously linearly recurrent. -/
theorem lieTensorPower_multiplicity_mod_prime_pow_linearlyRecurrent_of_forall_not_dvd
    (b : (IsKilling.rootSystem H).Base)
    (V : Type w) [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]
    [FiniteDimensional K V] {p : ℕ} (hp : p.Prime)
    (hcop : ¬ p ∣ Nat.card (IsKilling.rootSystem H).weylGroup)
    (h : ∀ n : ℕ, ¬ (p : ℤ) ∣ constantTerm (LieAlgebra.formalCharacterToLaurent b V ^ n))
    {a : ℕ} (ha : 1 ≤ a) {lam : Module.Dual K H} (hlam : TauCeti.IsDominantIntegral b lam) :
    InfiniteWord.IsLinearlyRecurrentOneSided fun n ↦
      (LieModule.isotypicMultiplicity K L (LieModule.TensorPower K L V n)
        (TauCeti.irreducibleQuotient b lam) : ZMod (p ^ a)) := by
  obtain ⟨c, _, hc⟩ := isotypicMultiplicity_tensorPower_mod_prime_pow_eq b V hlam hp hcop a
  have hlr := isLinearlyRecurrentOneSided_constantTerm_mod_prime_pow_of_forall_not_dvd
    hp ha (LieAlgebra.formalCharacterToLaurent b V) (weylMultiplicityKernelLaurent b hlam) h
  have heq : (fun n ↦ (LieModule.isotypicMultiplicity K L (LieModule.TensorPower K L V n)
        (TauCeti.irreducibleQuotient b lam) : ZMod (p ^ a))) =
      fun n ↦ c * ((constantTerm (LieAlgebra.formalCharacterToLaurent b V ^ n *
        weylMultiplicityKernelLaurent b hlam) : ℤ) : ZMod (p ^ a)) :=
    funext hc
  rw [heq]
  exact hlr.comp (fun x ↦ c * x)

/-- **Section 6 Theorem (density-`1` zero branch)**: if `p` is prime with `p ∤ |W|` and
`p ∣ ct[P^{n₀}]` for some `n₀ : ℕ`, then for every `a ≥ 1` and every dominant integral weight
`lam`, `([V^{\otimes n} : L(lam)] mod p^a)_{n ∈ ℕ}` simultaneously has `0` with asymptotic
natural density `1`. -/
theorem lieTensorPower_multiplicity_mod_prime_pow_density_one
    (b : (IsKilling.rootSystem H).Base)
    (V : Type w) [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]
    [FiniteDimensional K V] {p : ℕ} (hp : p.Prime)
    (hcop : ¬ p ∣ Nat.card (IsKilling.rootSystem H).weylGroup)
    (h : ∃ n₀ : ℕ, (p : ℤ) ∣ constantTerm (LieAlgebra.formalCharacterToLaurent b V ^ n₀))
    {a : ℕ} (ha : 1 ≤ a) {lam : Module.Dual K H} (hlam : TauCeti.IsDominantIntegral b lam) :
    HasAsymptoticDensity
      {n | (LieModule.isotypicMultiplicity K L (LieModule.TensorPower K L V n)
        (TauCeti.irreducibleQuotient b lam) : ZMod (p ^ a)) = 0} 1 := by
  obtain ⟨c, _, hc⟩ := isotypicMultiplicity_tensorPower_mod_prime_pow_eq b V hlam hp hcop a
  have hdens := hasAsymptoticDensity_one_constantTerm_mod_prime_pow
    hp ha (LieAlgebra.formalCharacterToLaurent b V) (weylMultiplicityKernelLaurent b hlam) h
  have hsub : {n | ((constantTerm (LieAlgebra.formalCharacterToLaurent b V ^ n *
      weylMultiplicityKernelLaurent b hlam) : ℤ) : ZMod (p ^ a)) = 0} ⊆
      {n | (LieModule.isotypicMultiplicity K L (LieModule.TensorPower K L V n)
        (TauCeti.irreducibleQuotient b lam) : ZMod (p ^ a)) = 0} := by
    intro n hn
    simp only [Set.mem_ofPred_eq] at hn ⊢
    rw [hc n, hn, mul_zero]
  rw [hasAsymptoticDensity_iff, Metric.tendsto_atTop] at hdens ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hdens ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1 := hN n hn
  have hle₁ := natInitialDensity_mono_set hsub n
  have hle₂ := natInitialDensity_le_one
    {n | (LieModule.isotypicMultiplicity K L (LieModule.TensorPower K L V n)
      (TauCeti.irreducibleQuotient b lam) : ZMod (p ^ a)) = 0} n
  rw [Real.dist_eq, abs_lt] at h1 ⊢
  constructor <;> linarith

/-- **Section 6 Theorem (simultaneous prime-power dichotomy)**: for any prime `p` not dividing
`|W|`, either for every `a ≥ 1` and every dominant integral weight `lam`, the sequences
`([V^{\otimes n} : L(lam)] mod p^a)_{n ∈ ℕ}` are simultaneously linearly recurrent, or else
all of those sequences simultaneously have `0` with asymptotic natural density `1`. -/
theorem lieTensorPower_multiplicity_mod_prime_pow_dichotomy
    (b : (IsKilling.rootSystem H).Base)
    (V : Type w) [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]
    [FiniteDimensional K V] {p : ℕ} (hp : p.Prime)
    (hcop : ¬ p ∣ Nat.card (IsKilling.rootSystem H).weylGroup) :
    (∀ (a : ℕ) (_ : 1 ≤ a) (lam : Module.Dual K H) (_ : TauCeti.IsDominantIntegral b lam),
      InfiniteWord.IsLinearlyRecurrentOneSided fun n ↦
        (LieModule.isotypicMultiplicity K L (LieModule.TensorPower K L V n)
          (TauCeti.irreducibleQuotient b lam) : ZMod (p ^ a))) ∨
    (∀ (a : ℕ) (_ : 1 ≤ a) (lam : Module.Dual K H) (_ : TauCeti.IsDominantIntegral b lam),
      HasAsymptoticDensity
        {n | (LieModule.isotypicMultiplicity K L (LieModule.TensorPower K L V n)
          (TauCeti.irreducibleQuotient b lam) : ZMod (p ^ a)) = 0} 1) := by
  by_cases h : ∀ n : ℕ, ¬ (p : ℤ) ∣ constantTerm (LieAlgebra.formalCharacterToLaurent b V ^ n)
  · exact Or.inl fun a ha lam hlam ↦
      lieTensorPower_multiplicity_mod_prime_pow_linearlyRecurrent_of_forall_not_dvd
        b V hp hcop h ha hlam
  · push Not at h
    exact Or.inr fun a ha lam hlam ↦
      lieTensorPower_multiplicity_mod_prime_pow_density_one b V hp hcop h ha hlam

/-- **Section 6 Theorem (repaired finite check-bound biconditional)**: for any prime `p ∤ |W|`,
assuming at least one `(a, lam)` (`1 ≤ a`, `lam` dominant integral) has a nonzero multiplicity
modulo `p^a`, all multiplicity sequences `([V^{\otimes n} : L(lam)] mod p^a)_{n ∈ ℕ}` are
simultaneously linearly recurrent if and only if `p ∤ ct[P^n]` for all `n < B_{P, p}`. -/
theorem lieTensorPower_multiplicity_mod_prime_pow_linearlyRecurrent_iff
    (b : (IsKilling.rootSystem H).Base)
    (V : Type w) [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]
    [FiniteDimensional K V] {p : ℕ} (hp : p.Prime)
    (hcop : ¬ p ∣ Nat.card (IsKilling.rootSystem H).weylGroup)
    (hne : ∃ (a : ℕ) (_ : 1 ≤ a) (lam : Module.Dual K H) (_ : TauCeti.IsDominantIntegral b lam)
      (n₁ : ℕ),
      (LieModule.isotypicMultiplicity K L (LieModule.TensorPower K L V n₁)
        (TauCeti.irreducibleQuotient b lam) : ZMod (p ^ a)) ≠ 0) :
    (∀ (a : ℕ) (_ : 1 ≤ a) (lam : Module.Dual K H) (_ : TauCeti.IsDominantIntegral b lam),
      InfiniteWord.IsLinearlyRecurrentOneSided fun n ↦
        (LieModule.isotypicMultiplicity K L (LieModule.TensorPower K L V n)
          (TauCeti.irreducibleQuotient b lam) : ZMod (p ^ a))) ↔
      ∀ n < rzCheckBound (Fintype.card b.support)
          (laurentDeg (LieAlgebra.formalCharacterToLaurent b V)) p,
        ¬ (p : ℤ) ∣ constantTerm (LieAlgebra.formalCharacterToLaurent b V ^ n) := by
  constructor
  · intro hall n _ hdvd
    obtain ⟨a, ha, lam, hlam, n₁, hn₁⟩ := hne
    have hdens := lieTensorPower_multiplicity_mod_prime_pow_density_one b V hp hcop
      ⟨n, hdvd⟩ ha hlam
    exact InfiniteWord.not_isUniformlyRecurrentOneSided_of_hasAsymptoticDensity_one
      hdens ⟨n₁, hn₁⟩ (hall a ha lam hlam).isUniformlyRecurrentOneSided
  · intro hbound a ha lam hlam
    refine lieTensorPower_multiplicity_mod_prime_pow_linearlyRecurrent_of_forall_not_dvd
      b V hp hcop (fun n hdvd ↦ ?_) ha hlam
    obtain ⟨n₀, hn₀_lt, hn₀_dvd⟩ := exists_lt_rzCheckBound_of_dvd_constantTerm hp ⟨n, hdvd⟩
    exact hbound n₀ hn₀_lt hn₀_dvd

end LieRepresentationTheory

/-! ### 2. Compiling Witnesses and Erratum Disproofs on $\mathfrak{sl}_2(K)$ -/

section Sl2ErrataWitnesses

private theorem slTwoWeight_zero_eq {K : Type*} [Field K] :
    TauCeti.slTwoWeight (0 : K) = 0 :=
  TauCeti.dual_ext_slTwoCartanGenerator <| by simp

private theorem isotypicMultiplicity_slTwo_tensorPower_zero
    {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (V : Type*) [AddCommGroup V] [Module K V]
    [LieRingModule (SpecialLinear.sl (Fin 2) K) V]
    [LieModule K (SpecialLinear.sl (Fin 2) K) V] [FiniteDimensional K V] :
    LieModule.isotypicMultiplicity K (SpecialLinear.sl (Fin 2) K)
      (LieModule.TensorPower K (SpecialLinear.sl (Fin 2) K) V 0)
      (TauCeti.irreducibleQuotient (TauCeti.slTwoPositiveBase K)
        (TauCeti.slTwoWeight (0 : K))) = 1 := by
  have h0_cast : (0 : K) = ((0 : ℕ) : K) := Nat.cast_zero.symm
  rw [h0_cast]
  have heq := LieAlgebra.isotypicMultiplicity_eq_constantTerm
    (TauCeti.slTwoPositiveBase K) 0 (V := V)
    (LieAlgebra.Sl2Std.isDominantIntegral_slTwoWeight_natCast 0)
  have h0 : TauCeti.slTwoWeight ((0 : ℕ) : K) = 0 := by simp [slTwoWeight_zero_eq]
  have hsw : LieAlgebra.singleWeightToLaurent (TauCeti.slTwoPositiveBase K)
      (-TauCeti.slTwoWeight ((0 : ℕ) : K))
      (LieAlgebra.Sl2Std.isDominantIntegral_slTwoWeight_natCast 0).isIntegralWeight.neg = 1 := by
    simp only [h0, neg_zero]
    exact LieAlgebra.singleWeightToLaurent_zero _
  have hprod : (LieAlgebra.formalCharacterToLaurent (TauCeti.slTwoPositiveBase K) V ^ 0 *
      (LieAlgebra.singleWeightToLaurent (TauCeti.slTwoPositiveBase K)
        (-TauCeti.slTwoWeight ((0 : ℕ) : K))
        (LieAlgebra.Sl2Std.isDominantIntegral_slTwoWeight_natCast 0).isIntegralWeight.neg *
        LieAlgebra.weylDenominatorToLaurent (TauCeti.slTwoPositiveBase K))).coeff 0 = 1 :=
    (congrArg (fun x : AddMonoidAlgebra ℤ
        (Fin (Fintype.card (TauCeti.slTwoPositiveBase K).support) → ℤ) ↦ x.coeff 0)
      (congrArg₂ (· * ·) (pow_zero _) (congrArg₂ (· * ·) hsw rfl))).trans <|
    (congrArg (fun x : AddMonoidAlgebra ℤ
        (Fin (Fintype.card (TauCeti.slTwoPositiveBase K).support) → ℤ) ↦ x.coeff 0)
      ((one_mul _).trans (one_mul _))).trans
      (LieAlgebra.coeff_weylDenominatorToLaurent_zero _)
  exact Nat.cast_eq_one.mp (heq.trans hprod)

private noncomputable def constMon (α : Type*) (m : ℤ) : AddMonoidAlgebra ℤ (α → ℤ) :=
  AddMonoidAlgebra.single (fun _ ↦ m) 1

private theorem constMon_zero (α : Type*) : constMon α 0 = 1 := by
  unfold constMon
  rw [AddMonoidAlgebra.one_def]
  rfl

private theorem constMon_mul (α : Type*) (a b : ℤ) :
    constMon α a * constMon α b = constMon α (a + b) := by
  unfold constMon
  rw [AddMonoidAlgebra.single_mul_single, one_mul]
  rfl

private theorem coeff_constMon_zero (α : Type*) [Nonempty α] (m : ℤ) :
    (constMon α m).coeff 0 = if m = 0 then 1 else 0 := by
  classical
  unfold constMon
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  obtain ⟨a₀⟩ := ‹Nonempty α›
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (congrFun h1 a₀) h2
  · exact absurd (funext fun _ ↦ h2) h1
  · rfl

private theorem constantTerm_slTwoMonomial {K : Type*} [Field K] [CharZero K] (m : ℤ) :
    constantTerm (LieAlgebra.Sl2Std.slTwoMonomial K m) = if m = 0 then 1 else 0 := by
  have : Nonempty (Fin (Fintype.card (TauCeti.slTwoPositiveBase K).support)) :=
    ⟨⟨0, by rw [LieAlgebra.Sl2Std.slTwo_support_card]; decide⟩⟩
  exact coeff_constMon_zero (Fin (Fintype.card (TauCeti.slTwoPositiveBase K).support)) m

private theorem constTerm_trinomial_square_mul_weylDenom_aux (α : Type*) [Nonempty α] :
    ((constMon α 1 + constMon α 0 + constMon α (-1)) ^ 2 *
      (constMon α 0 - constMon α (-2))).coeff 0 = 2 := by
  simp only [sq, add_mul, mul_add, mul_sub, constMon_mul]
  simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub,
    Finsupp.add_apply, Finsupp.sub_apply, coeff_constMon_zero]
  norm_num

private theorem constantTerm_trinomial_square_mul_weylDenom {K : Type*} [Field K] [CharZero K] :
    constantTerm
      ((1 + LieAlgebra.Sl2Std.slTwoMonomial K 1 + LieAlgebra.Sl2Std.slTwoMonomial K (-1)) ^ 2 *
        (1 - LieAlgebra.Sl2Std.slTwoMonomial K (-2))) = 2 := by
  let α := Fin (Fintype.card (TauCeti.slTwoPositiveBase K).support)
  have : Nonempty α := ⟨⟨0, by rw [LieAlgebra.Sl2Std.slTwo_support_card]; decide⟩⟩
  have h1 : (1 : AddMonoidAlgebra ℤ (α → ℤ)) = constMon α 0 := (constMon_zero α).symm
  have hprod :
      ((1 + LieAlgebra.Sl2Std.slTwoMonomial K 1 + LieAlgebra.Sl2Std.slTwoMonomial K (-1)) ^ 2 *
        (1 - LieAlgebra.Sl2Std.slTwoMonomial K (-2))).coeff 0 =
      ((constMon α 1 + constMon α 0 + constMon α (-1)) ^ 2 *
        (constMon α 0 - constMon α (-2))).coeff 0 :=
    congrArg (fun x : AddMonoidAlgebra ℤ (α → ℤ) ↦ x.coeff 0) <| congrArg₂ (· * ·)
      (congrArg (· ^ 2) (congrArg₂ (· + ·)
        ((congrArg₂ (· + ·) h1 rfl).trans (add_comm _ _)) rfl))
      (congrArg₂ (· - ·) h1 rfl)
  exact (constantTerm_def _).trans (hprod.trans (constTerm_trinomial_square_mul_weylDenom_aux α))

private theorem formalCharacterToLaurent_sl2Std_zero {K : Type*} [Field K] [CharZero K] :
    LieAlgebra.formalCharacterToLaurent (TauCeti.slTwoPositiveBase K) (TauCeti.Sl2Std K 0) = 1 := by
  have h := TauCeti.Sl2Std.formalCharacter_eq_sum K 0
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.val_zero,
    Nat.cast_zero, mul_zero, sub_zero] at h
  exact (LieAlgebra.formalCharacterToLaurent_def _ _).trans
    ((congrArg (LieAlgebra.weightAlgebraToLaurent _) h).trans
      (by rw [slTwoWeight_zero_eq]; exact LieAlgebra.weightAlgebraToLaurent_one _))

private theorem constantTerm_trinomial_zmod2_pow (r : ℕ) [NeZero r] (n : ℕ) :
    constantTerm ((1 + AddMonoidAlgebra.single (fun _ : Fin r ↦ (1 : ℤ)) (1 : ZMod 2) +
      AddMonoidAlgebra.single (fun _ : Fin r ↦ (-1 : ℤ)) (1 : ZMod 2)) ^ n) = 1 := by
  let Pbar : AddMonoidAlgebra (ZMod 2) (Fin r → ℤ) :=
    1 + AddMonoidAlgebra.single (fun _ ↦ (1 : ℤ)) 1 +
      AddMonoidAlgebra.single (fun _ ↦ (-1 : ℤ)) 1
  change constantTerm (Pbar ^ n) = 1
  have hsq : Pbar ^ 2 = expandVars 2 Pbar :=
    pow_prime_eq_expandVars_zmod Nat.prime_two Pbar
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rcases eq_or_ne m 0 with rfl | hm0
      · simp [constantTerm_one]
      · have hm_lt : m < m + m := by omega
        have hpow2 : Pbar ^ (m + m) = expandVars 2 (Pbar ^ m) := by
          rw [← two_mul, pow_mul, hsq, map_pow]
        rw [hpow2, constantTerm_def]
        have h0 : (0 : Fin r → ℤ) = fun _ ↦ ((2 : ℕ) : ℤ) * (0 : ℤ) := by ext _; simp
        conv_lhs => rw [h0, coeff_expandVars_mul (by decide : 0 < 2)]
        exact ih m hm_lt
    · have hm_lt : m < 2 * m + 1 := by omega
      have hpow_odd : Pbar ^ (2 * m + 1) = expandVars 2 (Pbar ^ m) * Pbar := by
        rw [pow_succ, pow_mul, hsq, map_pow]
      rw [hpow_odd]
      dsimp only [Pbar]
      rw [mul_add, mul_add, mul_one, constantTerm_add, constantTerm_add]
      have ht0 : constantTerm (expandVars 2 (Pbar ^ m)) = 1 := by
        rw [constantTerm_def]
        have h0 : (0 : Fin r → ℤ) = fun _ ↦ ((2 : ℕ) : ℤ) * (0 : ℤ) := by ext _; simp
        conv_lhs => rw [h0, coeff_expandVars_mul (by decide : 0 < 2)]
        exact ih m hm_lt
      let i₀ : Fin r := 0
      have ht1 : constantTerm
          (expandVars 2 (Pbar ^ m) * AddMonoidAlgebra.single (fun _ ↦ (1 : ℤ)) 1) = 0 := by
        rw [constantTerm_def, AddMonoidAlgebra.coeff_mul_single_apply, zero_add]
        by_cases hex : ∃ e' : Fin r → ℤ, (fun j ↦ (2 : ℤ) * e' j) = -(fun _ ↦ (1 : ℤ))
        · obtain ⟨e', he'⟩ := hex
          have hval := congrFun he' i₀
          simp at hval
          omega
        · simp [expandVars_def, AddMonoidAlgebra.coeff_mapDomain,
            Finsupp.mapDomain_of_notMem_range, hex]
      have ht2 : constantTerm
          (expandVars 2 (Pbar ^ m) * AddMonoidAlgebra.single (fun _ ↦ (-1 : ℤ)) 1) = 0 := by
        rw [constantTerm_def, AddMonoidAlgebra.coeff_mul_single_apply, zero_add]
        by_cases hex : ∃ e' : Fin r → ℤ, (fun j ↦ (2 : ℤ) * e' j) = -(fun _ ↦ (-1 : ℤ))
        · obtain ⟨e', he'⟩ := hex
          have hval := congrFun he' i₀
          simp at hval
          omega
        · simp [expandVars_def, AddMonoidAlgebra.coeff_mapDomain,
            Finsupp.mapDomain_of_notMem_range, hex]
      rw [ht0, ht1, ht2, add_zero, add_zero]

private lemma hasAsymptoticDensity_of_eq {S T : Set ℕ} {d : ℝ}
    (hST : S = T) (hS : HasAsymptoticDensity S d) : HasAsymptoticDensity T d := by
  cases hST
  exact hS

/-- **Compiling Erratum Disproof 1 (omitted negation in Section 6 Theorem)**:
for $\mathfrak{g} = \mathfrak{sl}_2(K)$ (`K` characteristic zero and algebraically closed, e.g.
$\overline{\mathbb{Q}}$), $p = 3$ ($3 \nmid |W| = 2$), and the standard representation $V = V(1)$,
$n_0 = 1 < B_{P, 3}$ satisfies $3 \mid \mathrm{ct}[P^1]$, yet for $a = 1$ and $\lambda = 0$ the
multiplicity sequence $([V^{\otimes n} : L(0)] \bmod 3)_{n \in \mathbb{N}}$ is *not* linearly
recurrent (it has asymptotic density $1$ of $0$ while
$[V^{\otimes 0} : L(0)] = 1 \not\equiv 0 \pmod 3$). -/
theorem slTwo_erratum_checkBound_sign_discrepancy
    {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] :
    1 < rzCheckBound (Fintype.card (TauCeti.slTwoPositiveBase K).support)
      (laurentDeg (LieAlgebra.formalCharacterToLaurent
        (TauCeti.slTwoPositiveBase K) (TauCeti.Sl2Std K 1))) 3 ∧
    (3 : ℤ) ∣ constantTerm (LieAlgebra.formalCharacterToLaurent
      (TauCeti.slTwoPositiveBase K) (TauCeti.Sl2Std K 1) ^ 1) ∧
    ¬ InfiniteWord.IsLinearlyRecurrentOneSided fun n ↦
      (LieModule.isotypicMultiplicity K (SpecialLinear.sl (Fin 2) K)
        (LieModule.TensorPower K (SpecialLinear.sl (Fin 2) K) (TauCeti.Sl2Std K 1) n)
        (TauCeti.irreducibleQuotient (TauCeti.slTwoPositiveBase K)
          (TauCeti.slTwoWeight (0 : K))) : ZMod 3) := by
  have hp : Nat.Prime 3 := by decide
  have hP_eq : LieAlgebra.formalCharacterToLaurent
      (TauCeti.slTwoPositiveBase K) (TauCeti.Sl2Std K 1) =
      LieAlgebra.Sl2Std.slTwoMonomial K 1 + LieAlgebra.Sl2Std.slTwoMonomial K (-1) :=
    LieAlgebra.Sl2Std.formalCharacterToLaurent_sl2Std_one
  have hct1 : constantTerm (LieAlgebra.formalCharacterToLaurent
      (TauCeti.slTwoPositiveBase K) (TauCeti.Sl2Std K 1) ^ 1) = 0 :=
    (congrArg constantTerm (pow_one _)).trans <|
      (congrArg constantTerm hP_eq).trans <|
        (constantTerm_add _ _).trans <|
          (congrArg₂ (· + ·) (constantTerm_slTwoMonomial 1) (constantTerm_slTwoMonomial (-1))).trans
            (by norm_num)
  have hbound_pos : 1 < rzCheckBound (Fintype.card (TauCeti.slTwoPositiveBase K).support)
      (laurentDeg (LieAlgebra.formalCharacterToLaurent
        (TauCeti.slTwoPositiveBase K) (TauCeti.Sl2Std K 1))) 3 := by
    rw [rzCheckBound_def]
    have h1 : 1 ≤ 3 ^ ((2 * (laurentDeg (LieAlgebra.formalCharacterToLaurent
        (TauCeti.slTwoPositiveBase K) (TauCeti.Sl2Std K 1)) - 1) + 1) ^
        Fintype.card (TauCeti.slTwoPositiveBase K).support) :=
      Nat.one_le_pow _ _ (by decide)
    exact lt_of_lt_of_le (by decide : 1 < 3 ^ 1) (Nat.pow_le_pow_right (by decide) h1)
  refine ⟨hbound_pos, ⟨0, by rw [hct1]; simp⟩, fun hlr ↦ ?_⟩
  let Q₀ := LieAlgebra.singleWeightToLaurent (TauCeti.slTwoPositiveBase K)
      (-TauCeti.slTwoWeight ((0 : ℕ) : K))
      (LieAlgebra.Sl2Std.isDominantIntegral_slTwoWeight_natCast 0).isIntegralWeight.neg *
    LieAlgebra.weylDenominatorToLaurent (TauCeti.slTwoPositiveBase K)
  have heq_mult : (fun n ↦ (LieModule.isotypicMultiplicity K (SpecialLinear.sl (Fin 2) K)
      (LieModule.TensorPower K (SpecialLinear.sl (Fin 2) K) (TauCeti.Sl2Std K 1) n)
      (TauCeti.irreducibleQuotient (TauCeti.slTwoPositiveBase K)
        (TauCeti.slTwoWeight (0 : K))) : ZMod 3)) =
    fun n ↦ ((constantTerm (LieAlgebra.formalCharacterToLaurent
      (TauCeti.slTwoPositiveBase K) (TauCeti.Sl2Std K 1) ^ n * Q₀) : ℤ) : ZMod 3) := by
    funext n
    have h0_cast : (0 : K) = ((0 : ℕ) : K) := Nat.cast_zero.symm
    have hstep0 := congrArg (fun c : K ↦
      (LieModule.isotypicMultiplicity K (SpecialLinear.sl (Fin 2) K)
        (LieModule.TensorPower K (SpecialLinear.sl (Fin 2) K) (TauCeti.Sl2Std K 1) n)
        (TauCeti.irreducibleQuotient (TauCeti.slTwoPositiveBase K)
          (TauCeti.slTwoWeight c)) : ZMod 3)) h0_cast
    have hm := LieAlgebra.isotypicMultiplicity_eq_constantTerm
      (TauCeti.slTwoPositiveBase K) n (V := TauCeti.Sl2Std K 1)
      (LieAlgebra.Sl2Std.isDominantIntegral_slTwoWeight_natCast 0)
    have hm3 := congrArg (Int.castRingHom (ZMod 3)) hm
    exact hstep0.trans (hm3.trans (congrArg (Int.castRingHom (ZMod 3)) (constantTerm_def _).symm))
  have hdens := hasAsymptoticDensity_one_constantTerm_mod_prime_pow hp (le_refl 1)
    (LieAlgebra.formalCharacterToLaurent (TauCeti.slTwoPositiveBase K) (TauCeti.Sl2Std K 1))
    Q₀ ⟨1, ⟨0, by rw [hct1]; simp⟩⟩
  have hlr' : InfiniteWord.IsLinearlyRecurrentOneSided fun n ↦
      ((constantTerm (LieAlgebra.formalCharacterToLaurent
        (TauCeti.slTwoPositiveBase K) (TauCeti.Sl2Std K 1) ^ n * Q₀) : ℤ) : ZMod 3) :=
    Eq.subst (motive := fun f : ℕ → ZMod 3 ↦ InfiniteWord.IsLinearlyRecurrentOneSided f)
      heq_mult hlr
  have h0_val : (LieModule.isotypicMultiplicity K (SpecialLinear.sl (Fin 2) K)
      (LieModule.TensorPower K (SpecialLinear.sl (Fin 2) K) (TauCeti.Sl2Std K 1) 0)
      (TauCeti.irreducibleQuotient (TauCeti.slTwoPositiveBase K)
        (TauCeti.slTwoWeight (0 : K))) : ZMod 3) = 1 := by
    rw [isotypicMultiplicity_slTwo_tensorPower_zero (TauCeti.Sl2Std K 1)]
    decide
  have h0_ne : ((constantTerm (LieAlgebra.formalCharacterToLaurent
      (TauCeti.slTwoPositiveBase K) (TauCeti.Sl2Std K 1) ^ 0 * Q₀) : ℤ) : ZMod 3) ≠ 0 := by
    rw [(congrFun heq_mult 0).symm.trans h0_val]
    decide
  exact InfiniteWord.not_isUniformlyRecurrentOneSided_of_hasAsymptoticDensity_one
    hdens ⟨0, h0_ne⟩ hlr'.isUniformlyRecurrentOneSided

/-- **Compiling Erratum Disproof 2 (Weyl-group order divisibility $p \mid |W|$)**:
for $\mathfrak{g} = \mathfrak{sl}_2(K)$ ($|W| = 2$), $p = 2$, and
$V = L(0) \oplus L(1)$ (`TauCeti.Sl2Std K 0 × TauCeti.Sl2Std K 1`), whose formal character is
$P(z) = 1 + z + z^{-1}$, we have $2 \mid |W|$ and $2 \nmid \mathrm{ct}[P^n]$ for all
$n \in \mathbb{N}$, and $\mathrm{ct}[P^n Q_0] = 2 \cdot [V^{\otimes n} : L(0)] \equiv 0 \pmod 2$
identically, whereas the true multiplicity sequence satisfies $[V^{\otimes 0} : L(0)] = 1$ and
$[V^{\otimes 2} : L(0)] = 2 \equiv 0 \pmod 2$. -/
theorem slTwo_erratum_weylGroup_divisibility_discrepancy
    {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] :
    2 ∣ Nat.card (IsKilling.rootSystem (TauCeti.slTwoDiagonalCartan K)).weylGroup ∧
    (∀ n : ℕ, ¬ (2 : ℤ) ∣ constantTerm (LieAlgebra.formalCharacterToLaurent
      (TauCeti.slTwoPositiveBase K) (TauCeti.Sl2Std K 0 × TauCeti.Sl2Std K 1) ^ n)) ∧
    (∀ n : ℕ, ((constantTerm (LieAlgebra.formalCharacterToLaurent
      (TauCeti.slTwoPositiveBase K) (TauCeti.Sl2Std K 0 × TauCeti.Sl2Std K 1) ^ n *
      weylMultiplicityKernelLaurent (TauCeti.slTwoPositiveBase K)
        (LieAlgebra.Sl2Std.isDominantIntegral_slTwoWeight_natCast 0)) : ℤ) : ZMod 2) = 0) ∧
    (LieModule.isotypicMultiplicity K (SpecialLinear.sl (Fin 2) K)
      (LieModule.TensorPower K (SpecialLinear.sl (Fin 2) K)
        (TauCeti.Sl2Std K 0 × TauCeti.Sl2Std K 1) 0)
      (TauCeti.irreducibleQuotient (TauCeti.slTwoPositiveBase K)
        (TauCeti.slTwoWeight (0 : K))) : ZMod 2) = 1 ∧
    (LieModule.isotypicMultiplicity K (SpecialLinear.sl (Fin 2) K)
      (LieModule.TensorPower K (SpecialLinear.sl (Fin 2) K)
        (TauCeti.Sl2Std K 0 × TauCeti.Sl2Std K 1) 2)
      (TauCeti.irreducibleQuotient (TauCeti.slTwoPositiveBase K)
        (TauCeti.slTwoWeight (0 : K))) : ZMod 2) = 0 := by
  have hW : Nat.card (IsKilling.rootSystem
      (TauCeti.slTwoDiagonalCartan K)).weylGroup = 2 :=
    LieAlgebra.Sl2Std.slTwo_weylGroup_card
  have hP_eq : LieAlgebra.formalCharacterToLaurent
      (TauCeti.slTwoPositiveBase K) (TauCeti.Sl2Std K 0 × TauCeti.Sl2Std K 1) =
      1 + LieAlgebra.Sl2Std.slTwoMonomial K 1 + LieAlgebra.Sl2Std.slTwoMonomial K (-1) :=
    (LieAlgebra.formalCharacterToLaurent_prod _).trans <|
      (congrArg₂ (· + ·) formalCharacterToLaurent_sl2Std_zero
        LieAlgebra.Sl2Std.formalCharacterToLaurent_sl2Std_one).trans
        (add_assoc _ _ _).symm
  have hct_odd : ∀ n : ℕ, ¬ (2 : ℤ) ∣ constantTerm (LieAlgebra.formalCharacterToLaurent
      (TauCeti.slTwoPositiveBase K) (TauCeti.Sl2Std K 0 × TauCeti.Sl2Std K 1) ^ n) := by
    have : NeZero (Fintype.card (TauCeti.slTwoPositiveBase K).support) :=
      ⟨by rw [LieAlgebra.Sl2Std.slTwo_support_card]; decide⟩
    let Φ := AddMonoidAlgebra.mapRingHom
      (Fin (Fintype.card (TauCeti.slTwoPositiveBase K).support) → ℤ) (Int.castRingHom (ZMod 2))
    have h2 : Φ (LieAlgebra.formalCharacterToLaurent (TauCeti.slTwoPositiveBase K)
          (TauCeti.Sl2Std K 0 × TauCeti.Sl2Std K 1)) =
        1 + AddMonoidAlgebra.single (fun _ ↦ (1 : ℤ)) (1 : ZMod 2) +
          AddMonoidAlgebra.single (fun _ ↦ (-1 : ℤ)) (1 : ZMod 2) :=
      (congrArg Φ hP_eq).trans <|
        (Φ.map_add _ _).trans <|
          congrArg₂ (· + ·)
            ((Φ.map_add _ _).trans (congrArg₂ (· + ·) Φ.map_one
              ((AddMonoidAlgebra.mapRingHom_single _ _ _).trans
                (congrArg (AddMonoidAlgebra.single _) (map_one _)))))
            ((AddMonoidAlgebra.mapRingHom_single _ _ _).trans
              (congrArg (AddMonoidAlgebra.single _) (map_one _)))
    intro n hdvd
    have hzero : ((constantTerm (LieAlgebra.formalCharacterToLaurent
        (TauCeti.slTwoPositiveBase K) (TauCeti.Sl2Std K 0 × TauCeti.Sl2Std K 1) ^ n) : ℤ) :
        ZMod 2) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (by exact_mod_cast hdvd)
    have h1 : Int.castRingHom (ZMod 2) (constantTerm (LieAlgebra.formalCharacterToLaurent
        (TauCeti.slTwoPositiveBase K) (TauCeti.Sl2Std K 0 × TauCeti.Sl2Std K 1) ^ n)) =
        constantTerm ((Φ (LieAlgebra.formalCharacterToLaurent (TauCeti.slTwoPositiveBase K)
          (TauCeti.Sl2Std K 0 × TauCeti.Sl2Std K 1))) ^ n) :=
      (constantTerm_map_ringHom (Int.castRingHom (ZMod 2)) _).symm.trans
        (congrArg constantTerm (map_pow Φ _ n))
    have hcast : ((constantTerm (LieAlgebra.formalCharacterToLaurent
        (TauCeti.slTwoPositiveBase K) (TauCeti.Sl2Std K 0 × TauCeti.Sl2Std K 1) ^ n) : ℤ) :
        ZMod 2) =
        constantTerm ((1 + AddMonoidAlgebra.single (fun _ ↦ (1 : ℤ)) (1 : ZMod 2) +
          AddMonoidAlgebra.single (fun _ ↦ (-1 : ℤ)) (1 : ZMod 2)) ^ n) :=
      h1.trans (congrArg (fun x ↦ constantTerm (x ^ n)) h2)
    rw [hcast, constantTerm_trinomial_zmod2_pow] at hzero
    exact absurd hzero (by decide)
  have hct_kernel_zero : ∀ n : ℕ, ((constantTerm (LieAlgebra.formalCharacterToLaurent
      (TauCeti.slTwoPositiveBase K) (TauCeti.Sl2Std K 0 × TauCeti.Sl2Std K 1) ^ n *
      weylMultiplicityKernelLaurent (TauCeti.slTwoPositiveBase K)
        (LieAlgebra.Sl2Std.isDominantIntegral_slTwoWeight_natCast 0)) : ℤ) : ZMod 2) = 0 := by
    intro n
    have hid := LieAlgebra.card_weylGroup_mul_isotypicMultiplicity_tensorPower_eq_constantTerm
      (TauCeti.slTwoPositiveBase K) (V := TauCeti.Sl2Std K 0 × TauCeti.Sl2Std K 1) n
      (LieAlgebra.Sl2Std.isDominantIntegral_slTwoWeight_natCast 0)
    have hcast := congrArg (Int.castRingHom (ZMod 2)) hid
    have hlhs : Int.castRingHom (ZMod 2)
        ((Nat.card (IsKilling.rootSystem (TauCeti.slTwoDiagonalCartan K)).weylGroup : ℤ) *
          LieModule.isotypicMultiplicity K (SpecialLinear.sl (Fin 2) K)
            (LieModule.TensorPower K (SpecialLinear.sl (Fin 2) K)
              (TauCeti.Sl2Std K 0 × TauCeti.Sl2Std K 1) n)
            (TauCeti.irreducibleQuotient (TauCeti.slTwoPositiveBase K)
              (TauCeti.slTwoWeight ((0 : ℕ) : K)))) = 0 := by
      rw [map_mul, map_natCast, hW, ZMod.natCast_self, zero_mul]
    have hrhs : Int.castRingHom (ZMod 2)
        ((LieAlgebra.formalCharacterToLaurent (TauCeti.slTwoPositiveBase K)
            (TauCeti.Sl2Std K 0 × TauCeti.Sl2Std K 1) ^ n *
          (AddMonoidAlgebra.invertWeightAlgebra (LieAlgebra.irreducibleFormalCharacterToLaurent
            (TauCeti.slTwoPositiveBase K)
            ⟨TauCeti.slTwoWeight ((0 : ℕ) : K),
              LieAlgebra.Sl2Std.isDominantIntegral_slTwoWeight_natCast 0⟩) *
           (LieAlgebra.weylDenominatorToLaurent (TauCeti.slTwoPositiveBase K) *
            AddMonoidAlgebra.invertWeightAlgebra (LieAlgebra.weylDenominatorToLaurent
              (TauCeti.slTwoPositiveBase K))))).coeff 0) =
        ((constantTerm (LieAlgebra.formalCharacterToLaurent
          (TauCeti.slTwoPositiveBase K) (TauCeti.Sl2Std K 0 × TauCeti.Sl2Std K 1) ^ n *
          weylMultiplicityKernelLaurent (TauCeti.slTwoPositiveBase K)
            (LieAlgebra.Sl2Std.isDominantIntegral_slTwoWeight_natCast 0)) : ℤ) : ZMod 2) := rfl
    exact hrhs.symm.trans (hcast.symm.trans hlhs)
  have hmult0 : (LieModule.isotypicMultiplicity K (SpecialLinear.sl (Fin 2) K)
      (LieModule.TensorPower K (SpecialLinear.sl (Fin 2) K)
        (TauCeti.Sl2Std K 0 × TauCeti.Sl2Std K 1) 0)
      (TauCeti.irreducibleQuotient (TauCeti.slTwoPositiveBase K)
        (TauCeti.slTwoWeight (0 : K))) : ZMod 2) = 1 := by
    rw [isotypicMultiplicity_slTwo_tensorPower_zero (TauCeti.Sl2Std K 0 × TauCeti.Sl2Std K 1)]
    simp
  have hmult2 : (LieModule.isotypicMultiplicity K (SpecialLinear.sl (Fin 2) K)
      (LieModule.TensorPower K (SpecialLinear.sl (Fin 2) K)
        (TauCeti.Sl2Std K 0 × TauCeti.Sl2Std K 1) 2)
      (TauCeti.irreducibleQuotient (TauCeti.slTwoPositiveBase K)
        (TauCeti.slTwoWeight (0 : K))) : ZMod 2) = 0 := by
    have h0_cast : (0 : K) = ((0 : ℕ) : K) := Nat.cast_zero.symm
    rw [h0_cast]
    have heq := LieAlgebra.isotypicMultiplicity_eq_constantTerm
      (TauCeti.slTwoPositiveBase K) 2 (V := TauCeti.Sl2Std K 0 × TauCeti.Sl2Std K 1)
      (LieAlgebra.Sl2Std.isDominantIntegral_slTwoWeight_natCast 0)
    have h0 : TauCeti.slTwoWeight ((0 : ℕ) : K) = 0 := by simp [slTwoWeight_zero_eq]
    have hsw : LieAlgebra.singleWeightToLaurent (TauCeti.slTwoPositiveBase K)
        (-TauCeti.slTwoWeight ((0 : ℕ) : K))
        (LieAlgebra.Sl2Std.isDominantIntegral_slTwoWeight_natCast 0).isIntegralWeight.neg = 1 := by
      simp only [h0, neg_zero]
      exact LieAlgebra.singleWeightToLaurent_zero _
    have hprod : (LieAlgebra.formalCharacterToLaurent (TauCeti.slTwoPositiveBase K)
          (TauCeti.Sl2Std K 0 × TauCeti.Sl2Std K 1) ^ 2 *
        (LieAlgebra.singleWeightToLaurent (TauCeti.slTwoPositiveBase K)
          (-TauCeti.slTwoWeight ((0 : ℕ) : K))
          (LieAlgebra.Sl2Std.isDominantIntegral_slTwoWeight_natCast 0).isIntegralWeight.neg *
          LieAlgebra.weylDenominatorToLaurent (TauCeti.slTwoPositiveBase K))).coeff 0 = 2 :=
      (congrArg (fun x : AddMonoidAlgebra ℤ
          (Fin (Fintype.card (TauCeti.slTwoPositiveBase K).support) → ℤ) ↦ x.coeff 0)
        (congrArg₂ (· * ·) (congrArg (· ^ 2) hP_eq)
          (congrArg₂ (· * ·) hsw
            LieAlgebra.Sl2Std.weylDenominatorToLaurent_slTwoPositiveBase))).trans <|
      (congrArg (fun x : AddMonoidAlgebra ℤ
          (Fin (Fintype.card (TauCeti.slTwoPositiveBase K).support) → ℤ) ↦ x.coeff 0)
        (congrArg₂ (· * ·) rfl (one_mul _))).trans <|
      (constantTerm_def _).symm.trans constantTerm_trinomial_square_mul_weylDenom
    have hnat : LieModule.isotypicMultiplicity K (SpecialLinear.sl (Fin 2) K)
        (LieModule.TensorPower K (SpecialLinear.sl (Fin 2) K)
          (TauCeti.Sl2Std K 0 × TauCeti.Sl2Std K 1) 2)
        (TauCeti.irreducibleQuotient (TauCeti.slTwoPositiveBase K)
          (TauCeti.slTwoWeight ((0 : ℕ) : K))) = 2 := by
      exact_mod_cast heq.trans hprod
    rw [hnat]
    decide
  exact ⟨⟨1, by omega⟩, hct_odd, hct_kernel_zero, hmult0, hmult2⟩

end Sl2ErrataWitnesses

end ConstantTermSeq

end Papers.arxiv_2503_21988
