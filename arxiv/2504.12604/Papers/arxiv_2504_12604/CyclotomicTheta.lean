module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyong Zheng, Fengxia Liu, Kun Tian,
   "Codes over Finite Ring $\mathbb{Z}_k$, MacWilliams Identity and Theta Function",
   arXiv:2504.12604 (v1), https://arxiv.org/abs/2504.12604v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_12604.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.RingTheory.Trace.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.RingTheory.Trace.Basic
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Normed.Ring.InfiniteSum

/-!
# Cyclotomic Construction A Lattices and Theta Functions

Formalization of Section V of `arXiv:2504.12604v1`: Construction A lattices over the ring of
integers $\mathfrak{D} = \mathcal{O}_K$ of the cyclotomic field $K = \mathbb{Q}(\zeta_p)$ for
an odd prime $p$, modulo the prime ideal $\mathfrak{B} = \langle 1 - \zeta_p \rangle$, together
with 1-dimensional and multivariable cyclotomic theta functions and their weight-enumerator
identities.

## Main declarations

- `Papers.arxiv_2504_12604.cyclotomicZeta`,
  `Papers.arxiv_2504_12604.cyclotomicPrimeIdeal`,
  `Papers.arxiv_2504_12604.cyclotomicQuotEquivZMod`,
  `Papers.arxiv_2504_12604.cyclotomicRedMap`,
  `Papers.arxiv_2504_12604.cyclotomicRed`: primitive $p$-th root $\zeta_p$, prime ideal
  $\mathfrak{B} = (\zeta_p - 1)$, canonical ring isomorphism
  $\mathcal{O}_K / \mathfrak{B} \simeq \mathbb{Z}_p$, and coordinatewise reduction $\rho$.
- `Papers.arxiv_2504_12604.cyclotomicCodeLattice`: preimage lattice
  $\Gamma_C = \rho^{-1}(C) \subseteq \mathcal{O}_K^n$ of a linear code $C \subseteq \mathbb{Z}_p^n$.
- `Papers.arxiv_2504_12604.cyclotomicConj`,
  `Papers.arxiv_2504_12604.cyclotomicNormForm`: complex conjugation on $K$ over $K^+$, the
  $K^+$-valued quadratic norm $x\overline{x}/p$, trace identities relating
  $\mathrm{Tr}_{K/\mathbb{Q}}$, $\mathrm{Tr}_{K^+/\mathbb{Q}}$, and complex
  embeddings, and integrality of $\mathrm{Tr}_{K^+/\mathbb{Q}}(x\overline{x}/p)$ when
  $C \subseteq C^\bot$.
- `Papers.arxiv_2504_12604.cyclotomicCosetTheta`,
  `Papers.arxiv_2504_12604.cyclotomicThetaLattice`,
  `Papers.arxiv_2504_12604.theorem4_cyclotomic_theta_eq_completeWeightEnum`: 1-dimensional
  cyclotomic theta functions, absolute summability, periodicity under $z \mapsto z + 1$ for
  self-orthogonal codes, and Theorem 4.
- `Papers.arxiv_2504_12604.cyclotomicTwistedTrace`,
  `Papers.arxiv_2504_12604.cyclotomicMultiCosetTheta`,
  `Papers.arxiv_2504_12604.cyclotomicMultiThetaLattice`,
  `Papers.arxiv_2504_12604.theorem5_1_cyclotomic_multiTheta`: higher-dimensional cyclotomic
  theta functions, Equation `(5.1)`, and comparison with $\mathrm{Tr}_{K^+/\mathbb{Q}}$ for
  conjugate-symmetric parameters.

## Source correspondence

- `arXiv:2504.12604v1`, Section I.C (`main.tex:130-165`) and Section V (`main.tex:677-741`).
- Quotient isomorphism and reduction formula (`main.tex:681-687`):
  `cyclotomic_ringOfIntegers_repr`, `cyclotomicQuotEquivZMod`,
  `cyclotomicRedMap_sum_int_mul_zeta_pow`, `cyclotomicCodeLattice`.
- Theorem 4 (`main.tex:159-162, 698-721`):
  `theorem4_cyclotomic_theta_eq_completeWeightEnum`,
  `trace_maxReal_cyclotomicNormForm_mem_int_of_isSelfOrthogonal`,
  `cyclotomicThetaLattice_vadd_one`.
- Higher-dimensional identity `(5.1)` (`main.tex:723-741`):
  `theorem5_1_cyclotomic_multiTheta`,
  `pi_mul_I_mul_twistedTrace_eq_two_mul_realTwistedTrace_of_conj_symm`.

## Formalization Notes

In `main.tex:729` and `main.tex:733`, the parameter $z \in \mathbb{H}^{p-1}$ has $p - 1$ complex
upper half-plane components indexed by the embeddings $K \hookrightarrow \mathbb{C}$, so
$\mathrm{Tr}_{K/\mathbb{Q}}(z x\overline{x}/p)$ is well-defined for arbitrary
$z \in \mathbb{H}^{p-1}$ (`cyclotomicTwistedTrace`), whereas writing
$2\pi i \mathrm{Tr}_{K^+/\mathbb{Q}}(z x\overline{x}/p)$ with the same symbol $z$ abuses
notation unless $z$ is conjugate-symmetric (descending to $\mathbb{H}^{(p-1)/2}$, indexed by
embeddings $K^+ \hookrightarrow \mathbb{C}$). Minor LaTeX typos appear in `main.tex:687`
($\mathfrak{D}$ for $\mathfrak{D}^n$) and `main.tex:710, 714` (stray `(z)` and omitted `\cdots`).
-/

public section

namespace Papers.arxiv_2504_12604

open NumberField IsCyclotomicExtension
open scoped BigOperators UpperHalfPlane ComplexConjugate

section CyclotomicReduction

/-- The canonical primitive `p`-th root of unity in `CyclotomicField p ℚ`. -/
noncomputable def cyclotomicZeta (p : ℕ) [Fact p.Prime] : CyclotomicField p ℚ :=
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  IsCyclotomicExtension.zeta p ℚ (CyclotomicField p ℚ)

theorem isPrimitiveRoot_cyclotomicZeta (p : ℕ) [Fact p.Prime] :
    IsPrimitiveRoot (cyclotomicZeta p) p := by
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  exact IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)

/-- The canonical primitive `p`-th root of unity viewed in `𝓞 (CyclotomicField p ℚ)`. -/
noncomputable def cyclotomicZetaInt (p : ℕ) [Fact p.Prime] : 𝓞 (CyclotomicField p ℚ) :=
  (isPrimitiveRoot_cyclotomicZeta p).toInteger

@[simp]
theorem coe_cyclotomicZetaInt (p : ℕ) [Fact p.Prime] :
    (cyclotomicZetaInt p : CyclotomicField p ℚ) = cyclotomicZeta p := by
  rfl

/-- The prime ideal `B = Ideal.span {ζ - 1}` in the ring of integers `𝓞 (CyclotomicField p ℚ)`,
where `ζ` is a primitive `p`-th root of unity (`main.tex:683`). -/
noncomputable def cyclotomicPrimeIdeal (p : ℕ) [Fact p.Prime] :
    Ideal (𝓞 (CyclotomicField p ℚ)) :=
  Ideal.span {cyclotomicZetaInt p - 1}

theorem cyclotomicPrimeIdeal_def (p : ℕ) [Fact p.Prime] :
    cyclotomicPrimeIdeal p = Ideal.span {cyclotomicZetaInt p - 1} := by
  rfl

/-- Any primitive `p`-th root of unity `η` in `CyclotomicField p ℚ` generates the same ideal
`(η - 1) = cyclotomicPrimeIdeal p`. -/
theorem cyclotomicPrimeIdeal_eq_span_of_isPrimitiveRoot {p : ℕ} [Fact p.Prime]
    {η : CyclotomicField p ℚ} (hη : IsPrimitiveRoot η p) :
    cyclotomicPrimeIdeal p = Ideal.span {hη.toInteger - 1} := by
  rw [cyclotomicPrimeIdeal_def, Ideal.span_singleton_eq_span_singleton]
  exact IsCyclotomicExtension.Rat.associated_sub_one_of_isPrimitiveRoot p
    (isPrimitiveRoot_cyclotomicZeta p) hη

theorem cyclotomicPrimeIdeal_isPrime (p : ℕ) [Fact p.Prime] :
    (cyclotomicPrimeIdeal p).IsPrime := by
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  rw [cyclotomicPrimeIdeal_def]
  exact IsCyclotomicExtension.Rat.isPrime_span_zeta_sub_one' p
    (isPrimitiveRoot_cyclotomicZeta p)

theorem natCast_mem_cyclotomicPrimeIdeal (p : ℕ) [Fact p.Prime] :
    (p : 𝓞 (CyclotomicField p ℚ)) ∈ cyclotomicPrimeIdeal p := by
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  rw [cyclotomicPrimeIdeal_def, Ideal.mem_span_singleton]
  exact (isPrimitiveRoot_cyclotomicZeta p).toInteger_sub_one_dvd_prime'

theorem intCast_mem_cyclotomicPrimeIdeal_iff {p : ℕ} [Fact p.Prime] (m : ℤ) :
    (m : 𝓞 (CyclotomicField p ℚ)) ∈ cyclotomicPrimeIdeal p ↔ (p : ℤ) ∣ m := by
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  rw [cyclotomicPrimeIdeal_def, Ideal.mem_span_singleton]
  exact IsCyclotomicExtension.Rat.zeta_sub_one_dvd_intCast_iff' p
    (isPrimitiveRoot_cyclotomicZeta p)

theorem card_quotient_cyclotomicPrimeIdeal (p : ℕ) [hp : Fact p.Prime] :
    Nat.card (𝓞 (CyclotomicField p ℚ) ⧸ cyclotomicPrimeIdeal p) = p := by
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  have hζ := isPrimitiveRoot_cyclotomicZeta p
  rw [cyclotomicPrimeIdeal_def, cyclotomicZetaInt, hζ.card_quotient_toInteger_sub_one]
  by_cases hp2 : p = 2
  · subst hp2
    have hζ2 : IsPrimitiveRoot (cyclotomicZeta 2) 2 := hζ
    rw [hζ2.norm_toInteger_sub_one_of_eq_two]
    decide
  · rw [hζ.norm_toInteger_sub_one_of_prime_ne_two' hp2, Int.natAbs_natCast]

private theorem charP_quotient_cyclotomicPrimeIdeal (p : ℕ) [hp : Fact p.Prime] :
    CharP (𝓞 (CyclotomicField p ℚ) ⧸ cyclotomicPrimeIdeal p) p := by
  have hprime := cyclotomicPrimeIdeal_isPrime p
  have : Nontrivial (𝓞 (CyclotomicField p ℚ) ⧸ cyclotomicPrimeIdeal p) :=
    Ideal.Quotient.nontrivial_iff.mpr hprime.ne_top
  refine (CharP.charP_iff_prime_eq_zero hp.out).mpr ?_
  rw [← map_natCast (Ideal.Quotient.mk (cyclotomicPrimeIdeal p)),
    Ideal.Quotient.eq_zero_iff_mem]
  exact natCast_mem_cyclotomicPrimeIdeal p

/-- Canonical ring isomorphism `𝓞 (CyclotomicField p ℚ) ⧸ B ≃+* ZMod p` (`main.tex:687`). -/
noncomputable def cyclotomicQuotEquivZMod (p : ℕ) [Fact p.Prime] :
    (𝓞 (CyclotomicField p ℚ) ⧸ cyclotomicPrimeIdeal p) ≃+* ZMod p := by
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  let _ := charP_quotient_cyclotomicPrimeIdeal p
  have : Finite (𝓞 (CyclotomicField p ℚ) ⧸ cyclotomicPrimeIdeal p) :=
    IsPrimitiveRoot.finite_quotient_span_sub_one' (isPrimitiveRoot_cyclotomicZeta p)
  let _ := Fintype.ofFinite (𝓞 (CyclotomicField p ℚ) ⧸ cyclotomicPrimeIdeal p)
  have hcard : Fintype.card (𝓞 (CyclotomicField p ℚ) ⧸ cyclotomicPrimeIdeal p) = p := by
    rw [← Nat.card_eq_fintype_card, card_quotient_cyclotomicPrimeIdeal p]
  exact (RingEquiv.ofBijective (ZMod.castHom (dvd_refl p) _)
    (ZMod.castHom_bijective (R := 𝓞 (CyclotomicField p ℚ) ⧸ cyclotomicPrimeIdeal p) hcard)).symm

theorem cyclotomicQuotEquivZMod_symm_natCast (p : ℕ) [Fact p.Prime] (k : ℕ) :
    (cyclotomicQuotEquivZMod p).symm (k : ZMod p) =
      Ideal.Quotient.mk (cyclotomicPrimeIdeal p) (k : 𝓞 (CyclotomicField p ℚ)) := by
  simp [cyclotomicQuotEquivZMod]

/-- Coordinate reduction ring homomorphism `𝓞 (CyclotomicField p ℚ) →+* ZMod p` induced by
`cyclotomicQuotEquivZMod`. -/
noncomputable def cyclotomicRedMap (p : ℕ) [Fact p.Prime] :
    𝓞 (CyclotomicField p ℚ) →+* ZMod p :=
  (cyclotomicQuotEquivZMod p).toRingHom.comp (Ideal.Quotient.mk (cyclotomicPrimeIdeal p))

theorem cyclotomicRedMap_def (p : ℕ) [Fact p.Prime] :
    cyclotomicRedMap p =
      (cyclotomicQuotEquivZMod p).toRingHom.comp (Ideal.Quotient.mk (cyclotomicPrimeIdeal p)) := by
  rfl

@[simp]
theorem cyclotomicRedMap_zeta {p : ℕ} [Fact p.Prime] {η : CyclotomicField p ℚ}
    (hη : IsPrimitiveRoot η p) :
    cyclotomicRedMap p hη.toInteger = 1 := by
  have hmem : hη.toInteger - 1 ∈ cyclotomicPrimeIdeal p := by
    rw [cyclotomicPrimeIdeal_eq_span_of_isPrimitiveRoot hη]
    exact Ideal.subset_span rfl
  have hmk : Ideal.Quotient.mk (cyclotomicPrimeIdeal p) hη.toInteger = 1 := by
    rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk (cyclotomicPrimeIdeal p)), ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem]
    exact hmem
  rw [cyclotomicRedMap_def, RingHom.comp_apply, hmk, map_one]

@[simp]
theorem cyclotomicRedMap_cyclotomicZetaInt (p : ℕ) [Fact p.Prime] :
    cyclotomicRedMap p (cyclotomicZetaInt p) = 1 :=
  cyclotomicRedMap_zeta (isPrimitiveRoot_cyclotomicZeta p)

/-- Every element of `𝓞 (CyclotomicField p ℚ)` admits an integral expansion
`∑ j : Fin (p - 1), (a j : 𝓞 K) * η ^ j` (`main.tex:681`). -/
theorem cyclotomic_ringOfIntegers_repr {p : ℕ} [hp : Fact p.Prime]
    {η : CyclotomicField p ℚ} (hη : IsPrimitiveRoot η p) (α : 𝓞 (CyclotomicField p ℚ)) :
    ∃ a : Fin (p - 1) → ℤ,
      α = ∑ j : Fin (p - 1), (a j : 𝓞 (CyclotomicField p ℚ)) * hη.toInteger ^ j.1 := by
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  let pb := hη.integralPowerBasis
  have hdim : pb.dim = p - 1 := by
    rw [IsPrimitiveRoot.integralPowerBasis_dim, Nat.totient_prime hp.out]
  refine ⟨fun j ↦ pb.basis.repr α (Fin.cast hdim.symm j), ?_⟩
  conv_lhs => rw [← pb.basis.sum_repr α]
  refine Finset.sum_bij (fun i _ ↦ Fin.cast hdim i) (fun _ _ ↦ Finset.mem_univ _)
    (fun i₁ i₂ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun j _ ↦ ⟨Fin.cast hdim.symm j, Finset.mem_univ _, by ext; simp⟩) (fun i _ ↦ ?_)
  dsimp only
  have hi : Fin.cast hdim.symm (Fin.cast hdim i) = i := by ext; simp
  rw [zsmul_eq_mul, pb.basis_eq_pow, hi, Fin.val_cast]
  have hgen : pb.gen = hη.toInteger := IsPrimitiveRoot.integralPowerBasis_gen hη
  rw [hgen]

/-- Reduction of `∑ j : Fin (p - 1), a j * η ^ j` modulo `B` equals `∑ j, a j mod p`
(`main.tex:685`). -/
theorem cyclotomicRedMap_sum_int_mul_zeta_pow {p : ℕ} [Fact p.Prime]
    {η : CyclotomicField p ℚ} (hη : IsPrimitiveRoot η p) (a : Fin (p - 1) → ℤ) :
    cyclotomicRedMap p
        (∑ j : Fin (p - 1), (a j : 𝓞 (CyclotomicField p ℚ)) * hη.toInteger ^ j.1) =
      ∑ j : Fin (p - 1), (a j : ZMod p) := by
  simp [cyclotomicRedMap_zeta hη]

theorem cyclotomicRedMap_eq_zero_iff {p : ℕ} [Fact p.Prime]
    (x : 𝓞 (CyclotomicField p ℚ)) :
    cyclotomicRedMap p x = 0 ↔ x ∈ cyclotomicPrimeIdeal p := by
  rw [cyclotomicRedMap_def, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, map_eq_zero_iff _ (cyclotomicQuotEquivZMod p).injective,
    Ideal.Quotient.eq_zero_iff_mem]

theorem cyclotomicRedMap_eq_iff {p : ℕ} [Fact p.Prime]
    (x : 𝓞 (CyclotomicField p ℚ)) (j : ZMod p) :
    cyclotomicRedMap p x = j ↔ x - (j.val : 𝓞 (CyclotomicField p ℚ)) ∈ cyclotomicPrimeIdeal p := by
  rw [← sub_eq_zero, ← cyclotomicRedMap_eq_zero_iff, map_sub, map_natCast,
    ZMod.natCast_zmod_val]

/-- The coset `𝔓 + j = {b + j | b ∈ 𝔓}` in `𝓞 (CyclotomicField p ℚ)` for `j : ZMod p`
(`main.tex:693`). -/
def cyclotomicCoset (p : ℕ) [Fact p.Prime] (j : ZMod p) : Set (𝓞 (CyclotomicField p ℚ)) :=
  {x | ∃ b ∈ cyclotomicPrimeIdeal p, x = b + (j.val : 𝓞 (CyclotomicField p ℚ))}

@[simp]
theorem mem_cyclotomicCoset_iff {p : ℕ} [Fact p.Prime] (j : ZMod p)
    (x : 𝓞 (CyclotomicField p ℚ)) :
    x ∈ cyclotomicCoset p j ↔ cyclotomicRedMap p x = j := by
  rw [cyclotomicRedMap_eq_iff]
  constructor
  · rintro ⟨b, hb, rfl⟩
    simpa using hb
  · intro hx
    exact ⟨x - (j.val : 𝓞 (CyclotomicField p ℚ)), hx, by ring⟩

theorem mem_cyclotomicCoset_iff_sub_intCast_mem {p : ℕ} [Fact p.Prime] {j : ZMod p}
    {m : ℤ} (hm : (m : ZMod p) = j) (x : 𝓞 (CyclotomicField p ℚ)) :
    x ∈ cyclotomicCoset p j ↔ x - (m : 𝓞 (CyclotomicField p ℚ)) ∈ cyclotomicPrimeIdeal p := by
  rw [mem_cyclotomicCoset_iff, ← sub_eq_zero, ← cyclotomicRedMap_eq_zero_iff, map_sub,
    map_intCast, hm]

/-- Coordinatewise reduction `ρ : 𝓞 K ^ n →+ (ZMod p)^n` modulo `B` (`main.tex:683`). -/
noncomputable def cyclotomicRed (p n : ℕ) [Fact p.Prime] :
    (Fin n → 𝓞 (CyclotomicField p ℚ)) →+ (Fin n → ZMod p) where
  toFun x i := cyclotomicRedMap p (x i)
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp

theorem cyclotomicRed_def (p n : ℕ) [Fact p.Prime] :
    cyclotomicRed p n =
      AddMonoidHom.mk' (fun x i ↦ cyclotomicRedMap p (x i)) (by intro x y; ext i; simp) := by
  ext x i
  rfl

@[simp]
theorem cyclotomicRed_apply (p n : ℕ) [Fact p.Prime]
    (x : Fin n → 𝓞 (CyclotomicField p ℚ)) (i : Fin n) :
    cyclotomicRed p n x i = cyclotomicRedMap p (x i) := by
  rfl

theorem cyclotomicRed_eq_iff {p n : ℕ} [Fact p.Prime]
    (x : Fin n → 𝓞 (CyclotomicField p ℚ)) (c : Fin n → ZMod p) :
    cyclotomicRed p n x = c ↔ ∀ i : Fin n, x i ∈ cyclotomicCoset p (c i) := by
  simp [funext_iff]

/-- The cyclotomic Construction A lattice `Γ_C = ρ⁻¹(C) ⊆ 𝓞 K ^ n` associated to a linear code
`C ⊆ (ZMod p)^n` (`main.tex:146, 687`). -/
noncomputable def cyclotomicCodeLattice (p : ℕ) {n : ℕ} [Fact p.Prime]
    (C : TauCeti.LinearCode (ZMod p) (Fin n)) :
    Submodule ℤ (Fin n → 𝓞 (CyclotomicField p ℚ)) :=
  (C.toAddSubgroup.comap (cyclotomicRed p n)).toIntSubmodule

@[simp]
theorem mem_cyclotomicCodeLattice_iff {p n : ℕ} [Fact p.Prime]
    {C : TauCeti.LinearCode (ZMod p) (Fin n)} {x : Fin n → 𝓞 (CyclotomicField p ℚ)} :
    x ∈ cyclotomicCodeLattice p C ↔ cyclotomicRed p n x ∈ C := by
  rfl

theorem cyclotomicCodeLattice_smul_mem {p n : ℕ} [Fact p.Prime]
    {C : TauCeti.LinearCode (ZMod p) (Fin n)} (a : 𝓞 (CyclotomicField p ℚ))
    {x : Fin n → 𝓞 (CyclotomicField p ℚ)} (hx : x ∈ cyclotomicCodeLattice p C) :
    a • x ∈ cyclotomicCodeLattice p C := by
  rw [mem_cyclotomicCodeLattice_iff] at hx ⊢
  have hsmul : cyclotomicRed p n (a • x) = cyclotomicRedMap p a • cyclotomicRed p n x := by
    ext i
    simp
  rw [hsmul]
  exact C.smul_mem (cyclotomicRedMap p a) hx

end CyclotomicReduction

section MaximalRealSubfieldAndTrace

/-- For an odd prime `p`, the cyclotomic field `CyclotomicField p ℚ` is a CM-field. -/
private theorem isCMField_cyclotomicField (p : ℕ) [Fact p.Prime] (hp2 : 2 < p) :
    NumberField.IsCMField (CyclotomicField p ℚ) := by
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  exact IsCyclotomicExtension.Rat.isCMField (CyclotomicField p ℚ) (S := {p})
    ⟨p, Set.mem_singleton p, hp2⟩

/-- Complex conjugation on `CyclotomicField p ℚ` fixing its maximal real subfield `K⁺`. -/
noncomputable def cyclotomicConj (p : ℕ) [Fact p.Prime] (hp2 : 2 < p) :
    CyclotomicField p ℚ ≃ₐ[NumberField.maximalRealSubfield (CyclotomicField p ℚ)]
      CyclotomicField p ℚ :=
  have : NumberField.IsCMField (CyclotomicField p ℚ) := isCMField_cyclotomicField p hp2
  NumberField.IsCMField.complexConj (CyclotomicField p ℚ)

/-- Restriction of complex conjugation to the ring of integers `𝓞 (CyclotomicField p ℚ)`. -/
noncomputable def cyclotomicIntConj (p : ℕ) [Fact p.Prime] (hp2 : 2 < p) :
    𝓞 (CyclotomicField p ℚ) ≃ₐ[𝓞 (NumberField.maximalRealSubfield (CyclotomicField p ℚ))]
      𝓞 (CyclotomicField p ℚ) :=
  have : NumberField.IsCMField (CyclotomicField p ℚ) := isCMField_cyclotomicField p hp2
  NumberField.IsCMField.ringOfIntegersComplexConj (CyclotomicField p ℚ)

@[simp]
theorem coe_cyclotomicIntConj {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (x : 𝓞 (CyclotomicField p ℚ)) :
    ((cyclotomicIntConj p hp2 x : 𝓞 (CyclotomicField p ℚ)) : CyclotomicField p ℚ) =
      cyclotomicConj p hp2 (x : CyclotomicField p ℚ) := by
  rfl

@[simp]
theorem complexEmbedding_cyclotomicConj {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (φ : CyclotomicField p ℚ →+* ℂ) (x : CyclotomicField p ℚ) :
    φ (cyclotomicConj p hp2 x) = star (φ x) := by
  have : NumberField.IsCMField (CyclotomicField p ℚ) := isCMField_cyclotomicField p hp2
  exact NumberField.IsCMField.complexEmbedding_complexConj (CyclotomicField p ℚ) φ x

@[simp]
theorem cyclotomicConj_apply_apply {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (x : CyclotomicField p ℚ) :
    cyclotomicConj p hp2 (cyclotomicConj p hp2 x) = x := by
  have : NumberField.IsCMField (CyclotomicField p ℚ) := isCMField_cyclotomicField p hp2
  exact NumberField.IsCMField.complexConj_apply_apply (CyclotomicField p ℚ) x

theorem cyclotomicConj_eq_self_iff {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (x : CyclotomicField p ℚ) :
    cyclotomicConj p hp2 x = x ↔ x ∈ NumberField.maximalRealSubfield (CyclotomicField p ℚ) := by
  have : NumberField.IsCMField (CyclotomicField p ℚ) := isCMField_cyclotomicField p hp2
  exact NumberField.IsCMField.complexConj_eq_self_iff (CyclotomicField p ℚ) x

/-- Hermitian inner product `x ȳ = ∑ i, x i * conj (y i)` on `Fin n → 𝓞 K` (`main.tex:687`). -/
noncomputable def cyclotomicInner {p n : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (x y : Fin n → 𝓞 (CyclotomicField p ℚ)) : CyclotomicField p ℚ :=
  ∑ i : Fin n, (x i : CyclotomicField p ℚ) * cyclotomicConj p hp2 (y i : CyclotomicField p ℚ)

theorem cyclotomicInner_def {p n : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (x y : Fin n → 𝓞 (CyclotomicField p ℚ)) :
    cyclotomicInner hp2 x y =
      ∑ i : Fin n, (x i : CyclotomicField p ℚ) * cyclotomicConj p hp2 (y i : CyclotomicField p ℚ) :=
  by rfl

theorem cyclotomicInner_self_mem_maxReal {p n : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (x : Fin n → 𝓞 (CyclotomicField p ℚ)) :
    cyclotomicInner hp2 x x ∈ NumberField.maximalRealSubfield (CyclotomicField p ℚ) := by
  rw [← cyclotomicConj_eq_self_iff hp2, cyclotomicInner_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, cyclotomicConj_apply_apply, mul_comm]

theorem cyclotomicInner_self_div_prime_mem_maxReal {p n : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (x : Fin n → 𝓞 (CyclotomicField p ℚ)) :
    cyclotomicInner hp2 x x / (p : CyclotomicField p ℚ) ∈
      NumberField.maximalRealSubfield (CyclotomicField p ℚ) :=
  Subfield.div_mem _ (cyclotomicInner_self_mem_maxReal hp2 x) (natCast_mem _ p)

/-- The single-coordinate real quadratic form `x x̄ / p ∈ K⁺` for `x : 𝓞 (CyclotomicField p ℚ)`. -/
noncomputable def cyclotomicSingleNormForm {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (x : 𝓞 (CyclotomicField p ℚ)) :
    NumberField.maximalRealSubfield (CyclotomicField p ℚ) :=
  ⟨(x : CyclotomicField p ℚ) * cyclotomicConj p hp2 (x : CyclotomicField p ℚ) /
      (p : CyclotomicField p ℚ),
    Subfield.div_mem _
      ((cyclotomicConj_eq_self_iff hp2 _).mp
        (by rw [map_mul, cyclotomicConj_apply_apply, mul_comm]))
      (natCast_mem _ p)⟩

/-- The `K⁺`-valued quadratic form `x x̄ / p ∈ K⁺` for `x : Fin n → 𝓞 (CyclotomicField p ℚ)`
(`main.tex:689`). -/
noncomputable def cyclotomicNormForm {p n : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (x : Fin n → 𝓞 (CyclotomicField p ℚ)) :
    NumberField.maximalRealSubfield (CyclotomicField p ℚ) :=
  ⟨cyclotomicInner hp2 x x / (p : CyclotomicField p ℚ),
    cyclotomicInner_self_div_prime_mem_maxReal hp2 x⟩

theorem cyclotomicNormForm_eq_sum {p n : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (x : Fin n → 𝓞 (CyclotomicField p ℚ)) :
    cyclotomicNormForm hp2 x = ∑ i : Fin n, cyclotomicSingleNormForm hp2 (x i) := by
  ext
  simp [cyclotomicNormForm, cyclotomicSingleNormForm, cyclotomicInner_def, Finset.sum_div]

/-- Trace identity `Tr_{K/ℚ}(u) = 2 * Tr_{K⁺/ℚ}(u)` for elements `u ∈ K⁺`. -/
theorem trace_cyclotomic_eq_two_mul_trace_maxReal {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (u : NumberField.maximalRealSubfield (CyclotomicField p ℚ)) :
    Algebra.trace ℚ (CyclotomicField p ℚ) (u : CyclotomicField p ℚ) =
      2 * Algebra.trace ℚ (NumberField.maximalRealSubfield (CyclotomicField p ℚ)) u := by
  have : NumberField.IsCMField (CyclotomicField p ℚ) := isCMField_cyclotomicField p hp2
  change Algebra.trace ℚ (CyclotomicField p ℚ)
      (algebraMap (NumberField.maximalRealSubfield (CyclotomicField p ℚ))
        (CyclotomicField p ℚ) u) = _
  rw [← Algebra.trace_trace (R := ℚ)
      (S := NumberField.maximalRealSubfield (CyclotomicField p ℚ)) (T := CyclotomicField p ℚ),
    Algebra.trace_algebraMap,
    Algebra.IsQuadraticExtension.finrank_eq_two
      (NumberField.maximalRealSubfield (CyclotomicField p ℚ)) (CyclotomicField p ℚ),
    map_nsmul, nsmul_eq_mul]
  norm_num

theorem two_mul_trace_maxReal_cyclotomicSingleNormForm {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (x : 𝓞 (CyclotomicField p ℚ)) :
    2 * Algebra.trace ℚ (NumberField.maximalRealSubfield (CyclotomicField p ℚ))
        (cyclotomicSingleNormForm hp2 x) =
      Algebra.trace ℚ (CyclotomicField p ℚ)
        ((x : CyclotomicField p ℚ) * cyclotomicConj p hp2 (x : CyclotomicField p ℚ) /
          (p : CyclotomicField p ℚ)) :=
  (trace_cyclotomic_eq_two_mul_trace_maxReal hp2 (cyclotomicSingleNormForm hp2 x)).symm

theorem two_mul_trace_maxReal_cyclotomicNormForm {p n : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (x : Fin n → 𝓞 (CyclotomicField p ℚ)) :
    2 * Algebra.trace ℚ (NumberField.maximalRealSubfield (CyclotomicField p ℚ))
        (cyclotomicNormForm hp2 x) =
      Algebra.trace ℚ (CyclotomicField p ℚ)
        (cyclotomicInner hp2 x x / (p : CyclotomicField p ℚ)) :=
  (trace_cyclotomic_eq_two_mul_trace_maxReal hp2 (cyclotomicNormForm hp2 x)).symm

/-- Real cast of `2 * Tr_{K⁺/ℚ}(x x̄ / p)` as the sum of squared complex embeddings
`∑ σ : K →+* ℂ, ‖σ x‖^2 / p`. -/
theorem two_mul_trace_maxReal_cyclotomicSingleNormForm_realCast {p : ℕ} [Fact p.Prime]
    (hp2 : 2 < p) (x : 𝓞 (CyclotomicField p ℚ)) :
    2 * (Algebra.trace ℚ (NumberField.maximalRealSubfield (CyclotomicField p ℚ))
        (cyclotomicSingleNormForm hp2 x) : ℝ) =
      ∑ σ : CyclotomicField p ℚ →+* ℂ, ‖σ (x : CyclotomicField p ℚ)‖ ^ 2 / (p : ℝ) := by
  apply Complex.ofReal_injective
  have htr : ((2 * (Algebra.trace ℚ (NumberField.maximalRealSubfield (CyclotomicField p ℚ))
        (cyclotomicSingleNormForm hp2 x) : ℚ) : ℚ) : ℂ) =
      algebraMap ℚ ℂ (Algebra.trace ℚ (CyclotomicField p ℚ)
        ((x : CyclotomicField p ℚ) * cyclotomicConj p hp2 (x : CyclotomicField p ℚ) /
          (p : CyclotomicField p ℚ))) := by
    rw [← two_mul_trace_maxReal_cyclotomicSingleNormForm hp2 x]
    simp
  have hsum := trace_eq_sum_embeddings ℂ (K := ℚ) (L := CyclotomicField p ℚ)
    (x := (x : CyclotomicField p ℚ) * cyclotomicConj p hp2 (x : CyclotomicField p ℚ) /
      (p : CyclotomicField p ℚ))
  rw [Fintype.sum_equiv (RingHom.equivRatAlgHom (CyclotomicField p ℚ) ℂ).symm
      (fun σ : CyclotomicField p ℚ →ₐ[ℚ] ℂ ↦ σ _)
      (fun σ : CyclotomicField p ℚ →+* ℂ ↦ σ _) (fun _ ↦ rfl)] at hsum
  push_cast
  rw [← Rat.cast_ofNat, ← Rat.cast_mul, htr, hsum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [map_div₀, map_mul, complexEmbedding_cyclotomicConj, RCLike.star_def, map_natCast,
    Complex.mul_conj']

theorem two_mul_trace_maxReal_cyclotomicNormForm_realCast {p n : ℕ} [Fact p.Prime]
    (hp2 : 2 < p) (x : Fin n → 𝓞 (CyclotomicField p ℚ)) :
    2 * (Algebra.trace ℚ (NumberField.maximalRealSubfield (CyclotomicField p ℚ))
        (cyclotomicNormForm hp2 x) : ℝ) =
      ∑ i : Fin n, ∑ σ : CyclotomicField p ℚ →+* ℂ,
        ‖σ (x i : CyclotomicField p ℚ)‖ ^ 2 / (p : ℝ) := by
  rw [cyclotomicNormForm_eq_sum, map_sum, Rat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact two_mul_trace_maxReal_cyclotomicSingleNormForm_realCast hp2 (x i)

private theorem cyclotomicIntConj_zeta {p : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p) :
    cyclotomicIntConj p hp2 (cyclotomicZetaInt p) = cyclotomicZetaInt p ^ (p - 1) := by
  have hζ := isPrimitiveRoot_cyclotomicZeta p
  apply RingOfIntegers.coe_injective
  obtain ⟨φ⟩ := (inferInstance : Nonempty (CyclotomicField p ℚ →+* ℂ))
  apply φ.injective
  have hnorm : ‖φ (cyclotomicZetaInt p : CyclotomicField p ℚ)‖ = 1 := by
    have hpow : ‖φ (cyclotomicZetaInt p : CyclotomicField p ℚ)‖ ^ p = 1 := by
      rw [← norm_pow, ← map_pow, coe_cyclotomicZetaInt, hζ.pow_eq_one, map_one, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hp.out.ne_zero).mp hpow
  have hmul : φ (cyclotomicZetaInt p : CyclotomicField p ℚ) *
      star (φ (cyclotomicZetaInt p : CyclotomicField p ℚ)) = 1 := by
    rw [RCLike.star_def, Complex.mul_conj', hnorm]
    norm_num
  have hmul2 : φ (cyclotomicZetaInt p : CyclotomicField p ℚ) *
      φ (cyclotomicZetaInt p : CyclotomicField p ℚ) ^ (p - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel hp.out.pos, coe_cyclotomicZetaInt, ← map_pow,
      hζ.pow_eq_one, map_one]
  simp only [← RingOfIntegers.coe_eq_algebraMap, coe_cyclotomicIntConj, map_pow,
    complexEmbedding_cyclotomicConj]
  refine mul_left_cancel₀ (fun h0 ↦ ?_) (hmul.trans hmul2.symm)
  rw [coe_cyclotomicZetaInt] at h0
  simp [h0] at hnorm

private theorem cyclotomicRedMap_cyclotomicIntConj {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (y : 𝓞 (CyclotomicField p ℚ)) :
    cyclotomicRedMap p (cyclotomicIntConj p hp2 y) = cyclotomicRedMap p y := by
  have hconj_gen : cyclotomicIntConj p hp2 (cyclotomicZetaInt p - 1) ∈ cyclotomicPrimeIdeal p := by
    rw [← cyclotomicRedMap_eq_zero_iff, map_sub, map_one, cyclotomicIntConj_zeta hp2, map_sub,
      map_pow (cyclotomicRedMap p), cyclotomicRedMap_cyclotomicZetaInt p, one_pow, map_one,
      sub_self]
  have hconj_ideal : ∀ b ∈ cyclotomicPrimeIdeal p,
      cyclotomicIntConj p hp2 b ∈ cyclotomicPrimeIdeal p := by
    intro b hb
    rw [cyclotomicPrimeIdeal_def, Ideal.mem_span_singleton] at hb
    obtain ⟨q, rfl⟩ := hb
    rw [map_mul]
    exact Ideal.mul_mem_right _ _ hconj_gen
  let m : ℤ := (cyclotomicRedMap p y).val
  have hm : (m : ZMod p) = cyclotomicRedMap p y := by simp [m]
  have hsub : y - (m : 𝓞 (CyclotomicField p ℚ)) ∈ cyclotomicPrimeIdeal p :=
    (mem_cyclotomicCoset_iff_sub_intCast_mem hm y).mp ((mem_cyclotomicCoset_iff _ _).mpr rfl)
  have hsub' : cyclotomicIntConj p hp2 y - (m : 𝓞 (CyclotomicField p ℚ)) ∈
      cyclotomicPrimeIdeal p := by
    have heq : cyclotomicIntConj p hp2 (y - (m : 𝓞 (CyclotomicField p ℚ))) =
        cyclotomicIntConj p hp2 y - (m : 𝓞 (CyclotomicField p ℚ)) := by
      rw [map_sub, map_intCast]
    rw [← heq]
    exact hconj_ideal _ hsub
  rw [← hm, ← sub_eq_zero, ← map_intCast (cyclotomicRedMap p) m, ← map_sub,
    cyclotomicRedMap_eq_zero_iff]
  exact hsub'

/-- When `C ≤ dualCode C` (`C ⊂ C^⊥`), `Tr_{K⁺/ℚ}(x x̄ / p)` is an integer for every
`x ∈ cyclotomicCodeLattice p C` (`main.tex:144, 679`). -/
theorem trace_maxReal_cyclotomicNormForm_mem_int_of_isSelfOrthogonal {p n : ℕ}
    [hp : Fact p.Prime] (hp2 : 2 < p) {C : TauCeti.LinearCode (ZMod p) (Fin n)}
    (hC : IsSelfOrthogonal C) {x : Fin n → 𝓞 (CyclotomicField p ℚ)}
    (hx : x ∈ cyclotomicCodeLattice p C) :
    ∃ m : ℤ, Algebra.trace ℚ (NumberField.maximalRealSubfield (CyclotomicField p ℚ))
      (cyclotomicNormForm hp2 x) = m := by
  let u_int : 𝓞 (CyclotomicField p ℚ) := ∑ i : Fin n, x i * cyclotomicIntConj p hp2 (x i)
  have hu_coe : (u_int : CyclotomicField p ℚ) = cyclotomicInner hp2 x x := by
    simp [u_int, cyclotomicInner_def]
  have hred_u : cyclotomicRedMap p u_int = 0 := by
    simp only [u_int, map_sum, map_mul, cyclotomicRedMap_cyclotomicIntConj hp2]
    have hc : cyclotomicRed p n x ∈ C := (mem_cyclotomicCodeLattice_iff).mp hx
    have horth := (isSelfOrthogonal_iff C).mp hC (cyclotomicRed p n x) hc (cyclotomicRed p n x) hc
    rw [codeInner_def] at horth
    simpa [cyclotomicRed_apply] using horth
  have hu_mem : u_int ∈ cyclotomicPrimeIdeal p :=
    (cyclotomicRedMap_eq_zero_iff u_int).mp hred_u
  have hζ := isPrimitiveRoot_cyclotomicZeta p
  have hgal_ideal : ∀ σ : CyclotomicField p ℚ ≃ₐ[ℚ] CyclotomicField p ℚ,
      RingOfIntegers.mapAlgEquiv σ u_int ∈ cyclotomicPrimeIdeal p := by
    intro σ
    rw [cyclotomicPrimeIdeal_def, Ideal.mem_span_singleton] at hu_mem ⊢
    obtain ⟨q, hq⟩ := hu_mem
    have hpow : (σ (cyclotomicZetaInt p : CyclotomicField p ℚ)) ^ p = 1 := by
      rw [coe_cyclotomicZetaInt, ← map_pow, hζ.pow_eq_one, map_one]
    obtain ⟨k, _, hk⟩ := hζ.eq_pow_of_pow_eq_one hpow
    have hk_int : RingOfIntegers.mapAlgEquiv σ (cyclotomicZetaInt p) =
        cyclotomicZetaInt p ^ k := by
      apply RingOfIntegers.coe_injective
      change σ (cyclotomicZetaInt p : CyclotomicField p ℚ) =
        (cyclotomicZetaInt p : CyclotomicField p ℚ) ^ k
      simpa only [coe_cyclotomicZetaInt] using hk.symm
    have hdvd : cyclotomicZetaInt p - 1 ∣
        RingOfIntegers.mapAlgEquiv σ (cyclotomicZetaInt p - 1) := by
      rw [map_sub, map_one, hk_int]
      simpa using sub_dvd_pow_sub_pow (cyclotomicZetaInt p) 1 k
    rw [hq, map_mul]
    exact dvd_mul_of_dvd_left hdvd _
  have htr_sum : (Algebra.trace ℤ (𝓞 (CyclotomicField p ℚ)) u_int :
        𝓞 (CyclotomicField p ℚ)) =
      ∑ σ : CyclotomicField p ℚ ≃ₐ[ℚ] CyclotomicField p ℚ,
        RingOfIntegers.mapAlgEquiv σ u_int := by
    have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
      CyclotomicField.isCyclotomicExtension p ℚ
    have : IsGalois ℚ (CyclotomicField p ℚ) := IsCyclotomicExtension.isGalois {p} ℚ _
    apply RingOfIntegers.coe_injective
    have h1 := trace_eq_sum_automorphisms (K := ℚ) (L := CyclotomicField p ℚ)
      (u_int : CyclotomicField p ℚ)
    have h2 : algebraMap ℚ (CyclotomicField p ℚ)
          (Algebra.trace ℚ (CyclotomicField p ℚ) (u_int : CyclotomicField p ℚ)) =
        ((Algebra.trace ℤ (𝓞 (CyclotomicField p ℚ)) u_int : ℤ) : CyclotomicField p ℚ) := by
      have hloc := Algebra.trace_localization ℤ (nonZeroDivisors ℤ)
        (Rₘ := ℚ) (Sₘ := CyclotomicField p ℚ) u_int
      simp only [eq_intCast, ← RingOfIntegers.coe_eq_algebraMap] at hloc
      rw [hloc, map_intCast]
    rw [h2] at h1
    push_cast [RingOfIntegers.coe_eq_algebraMap] at h1 ⊢
    exact h1
  have htr_mem : ((Algebra.trace ℤ (𝓞 (CyclotomicField p ℚ)) u_int : ℤ) :
      𝓞 (CyclotomicField p ℚ)) ∈ cyclotomicPrimeIdeal p := by
    rw [htr_sum]
    exact Ideal.sum_mem _ fun σ _ ↦ hgal_ideal σ
  have hp_dvd : (p : ℤ) ∣ Algebra.trace ℤ (𝓞 (CyclotomicField p ℚ)) u_int :=
    (intCast_mem_cyclotomicPrimeIdeal_iff _).mp htr_mem
  have hu_plus_mem : (u_int : CyclotomicField p ℚ) ∈
      NumberField.maximalRealSubfield (CyclotomicField p ℚ) :=
    hu_coe ▸ cyclotomicInner_self_mem_maxReal hp2 x
  have hu_plus_int : IsIntegral ℤ
      (⟨(u_int : CyclotomicField p ℚ), hu_plus_mem⟩ :
        NumberField.maximalRealSubfield (CyclotomicField p ℚ)) :=
    isIntegral_algebraMap_iff.mp u_int.isIntegral_coe
  let u_plus_int : 𝓞 (NumberField.maximalRealSubfield (CyclotomicField p ℚ)) :=
    ⟨⟨(u_int : CyclotomicField p ℚ), hu_plus_mem⟩, hu_plus_int⟩
  have htr_rel : Algebra.trace ℤ (𝓞 (CyclotomicField p ℚ)) u_int =
      2 * Algebra.trace ℤ (𝓞 (NumberField.maximalRealSubfield (CyclotomicField p ℚ)))
        u_plus_int := by
    apply Int.cast_injective (α := ℚ)
    simp only [Int.cast_mul, Int.cast_ofNat]
    have hloc1 := Algebra.trace_localization ℤ (nonZeroDivisors ℤ)
      (Rₘ := ℚ) (Sₘ := CyclotomicField p ℚ) u_int
    have hloc2 := Algebra.trace_localization ℤ (nonZeroDivisors ℤ)
      (Rₘ := ℚ) (Sₘ := NumberField.maximalRealSubfield (CyclotomicField p ℚ)) u_plus_int
    simp only [eq_intCast, ← RingOfIntegers.coe_eq_algebraMap] at hloc1 hloc2
    rw [← hloc1, ← hloc2]
    exact trace_cyclotomic_eq_two_mul_trace_maxReal hp2
      (u_plus_int : NumberField.maximalRealSubfield (CyclotomicField p ℚ))
  rw [htr_rel] at hp_dvd
  have hcop : IsCoprime (p : ℤ) 2 := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
    exact hp.out.coprime_iff_not_dvd.mpr fun h ↦ by have := Nat.le_of_dvd (by omega) h; omega
  obtain ⟨m, hm⟩ := hcop.dvd_of_dvd_mul_left hp_dvd
  refine ⟨m, ?_⟩
  have htr_plus_q : Algebra.trace ℚ (NumberField.maximalRealSubfield (CyclotomicField p ℚ))
      (u_plus_int : NumberField.maximalRealSubfield (CyclotomicField p ℚ)) =
      (p : ℚ) * (m : ℚ) := by
    have hloc := Algebra.trace_localization ℤ (nonZeroDivisors ℤ)
      (Rₘ := ℚ) (Sₘ := NumberField.maximalRealSubfield (CyclotomicField p ℚ)) u_plus_int
    simp only [eq_intCast, ← RingOfIntegers.coe_eq_algebraMap] at hloc
    rw [hloc]
    exact_mod_cast hm
  have hform : cyclotomicNormForm hp2 x =
      (p : NumberField.maximalRealSubfield (CyclotomicField p ℚ))⁻¹ *
        (u_plus_int : NumberField.maximalRealSubfield (CyclotomicField p ℚ)) := by
    ext
    change cyclotomicInner hp2 x x / (p : CyclotomicField p ℚ) =
      (p : CyclotomicField p ℚ)⁻¹ * (u_int : CyclotomicField p ℚ)
    rw [hu_coe, div_eq_inv_mul]
  rw [hform,
    show ((p : NumberField.maximalRealSubfield (CyclotomicField p ℚ))⁻¹ *
        (u_plus_int : NumberField.maximalRealSubfield (CyclotomicField p ℚ))) =
      (p : ℚ)⁻¹ • (u_plus_int : NumberField.maximalRealSubfield (CyclotomicField p ℚ)) by
        simp [Algebra.smul_def],
    LinearMap.map_smul, smul_eq_mul, htr_plus_q]
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  field_simp [hp0]

end MaximalRealSubfieldAndTrace

section CyclotomicTheta1D

/-- The `j`-th 1-dimensional cyclotomic coset theta function
`ϑ_j(z) = ∑_{x ∈ 𝔓 + j} exp(2π i z Tr_{K⁺/ℚ}(x x̄ / p))` (`main.tex:155, 693`). -/
noncomputable def cyclotomicCosetTheta {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (j : ZMod p) (z : ℍ) : ℂ :=
  ∑' x : cyclotomicCoset p j,
    Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) *
      ((Algebra.trace ℚ (NumberField.maximalRealSubfield (CyclotomicField p ℚ))
        (cyclotomicSingleNormForm hp2 x.1) : ℚ) : ℂ))

theorem cyclotomicCosetTheta_def {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (j : ZMod p) (z : ℍ) :
    cyclotomicCosetTheta hp2 j z =
      ∑' x : cyclotomicCoset p j,
        Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) *
          ((Algebra.trace ℚ (NumberField.maximalRealSubfield (CyclotomicField p ℚ))
            (cyclotomicSingleNormForm hp2 x.1) : ℚ) : ℂ)) := by
  rfl

/-- The 1-dimensional theta function `ϑ_{Γ_C}(z) = ∑_{x ∈ Γ_C} exp(2π i z Tr_{K⁺/ℚ}(x x̄ / p))`
of the cyclotomic lattice `Γ_C = ρ⁻¹(C)` (`main.tex:149, 689`). -/
noncomputable def cyclotomicThetaLattice {p n : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (C : TauCeti.LinearCode (ZMod p) (Fin n)) (z : ℍ) : ℂ :=
  ∑' x : cyclotomicCodeLattice p C,
    Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) *
      ((Algebra.trace ℚ (NumberField.maximalRealSubfield (CyclotomicField p ℚ))
        (cyclotomicNormForm hp2 x.1) : ℚ) : ℂ))

theorem cyclotomicThetaLattice_def {p n : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (C : TauCeti.LinearCode (ZMod p) (Fin n)) (z : ℍ) :
    cyclotomicThetaLattice hp2 C z =
      ∑' x : cyclotomicCodeLattice p C,
        Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) *
          ((Algebra.trace ℚ (NumberField.maximalRealSubfield (CyclotomicField p ℚ))
            (cyclotomicNormForm hp2 x.1) : ℚ) : ℂ)) := by
  rfl

private theorem summable_cyclotomic_gaussian {p : ℕ} {c : ℝ} (hc : 0 < c) :
    Summable fun x : 𝓞 (CyclotomicField p ℚ) ↦
      Real.exp (-c * ∑ σ : CyclotomicField p ℚ →+* ℂ, ‖σ (x : CyclotomicField p ℚ)‖ ^ 2) := by
  classical
  let emb : 𝓞 (CyclotomicField p ℚ) →
      NumberField.mixedEmbedding.integerLattice (CyclotomicField p ℚ) := fun x ↦
    ⟨NumberField.mixedEmbedding (CyclotomicField p ℚ) (x : CyclotomicField p ℚ),
      LinearMap.mem_range.mpr ⟨x, rfl⟩⟩
  have hemb : Function.Injective emb := fun x y h ↦ by
    apply RingOfIntegers.coe_injective
    apply NumberField.mixedEmbedding_injective (CyclotomicField p ℚ)
    exact congrArg Subtype.val h
  have hlat : Summable fun x : 𝓞 (CyclotomicField p ℚ) ↦
      Real.exp (-c * ‖NumberField.mixedEmbedding (CyclotomicField p ℚ)
        (x : CyclotomicField p ℚ)‖ ^ 2) := by
    have hs := (ZLattice.summable_exp_neg_mul_norm_add_sq
      (NumberField.mixedEmbedding.integerLattice (CyclotomicField p ℚ)) hc 0).comp_injective hemb
    simpa [Function.comp_def, emb] using hs
  refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun x ↦ ?_) hlat
  rw [Real.exp_le_exp]
  have hle : ‖NumberField.mixedEmbedding (CyclotomicField p ℚ) (x : CyclotomicField p ℚ)‖ ^ 2 ≤
      ∑ σ : CyclotomicField p ℚ →+* ℂ, ‖σ (x : CyclotomicField p ℚ)‖ ^ 2 := by
    rw [NumberField.mixedEmbedding.norm_eq_sup'_normAtPlace]
    obtain ⟨w, _, hw⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun w : NumberField.InfinitePlace (CyclotomicField p ℚ) ↦
        NumberField.mixedEmbedding.normAtPlace w
          (NumberField.mixedEmbedding (CyclotomicField p ℚ) (x : CyclotomicField p ℚ)))
    rw [hw, NumberField.mixedEmbedding.normAtPlace_apply,
      ← NumberField.InfinitePlace.norm_embedding_eq]
    exact Finset.single_le_sum (fun σ _ ↦ sq_nonneg ‖σ (x : CyclotomicField p ℚ)‖)
      (Finset.mem_univ w.embedding)
  nlinarith

private theorem summable_norm_cyclotomicSingleTerm_general {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (w : (CyclotomicField p ℚ →+* ℂ) → ℍ) :
    Summable fun x : 𝓞 (CyclotomicField p ℚ) ↦
      ‖Complex.exp (Real.pi * Complex.I * ∑ σ : CyclotomicField p ℚ →+* ℂ,
        (w σ : ℂ) * σ ((x : CyclotomicField p ℚ) *
          cyclotomicConj p hp2 (x : CyclotomicField p ℚ) / (p : CyclotomicField p ℚ)))‖ := by
  classical
  let y : ℝ := Finset.univ.inf' Finset.univ_nonempty
    (fun σ : CyclotomicField p ℚ →+* ℂ ↦ (w σ).im)
  have hy_pos : 0 < y := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun σ _ ↦ (w σ).im_pos
  have hc_pos : 0 < Real.pi * y / (p : ℝ) := by positivity
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun x ↦ ?_)
    (summable_cyclotomic_gaussian hc_pos)
  rw [Complex.norm_exp, Real.exp_le_exp]
  have hre : (Real.pi * Complex.I * ∑ σ : CyclotomicField p ℚ →+* ℂ,
      (w σ : ℂ) * σ ((x : CyclotomicField p ℚ) *
        cyclotomicConj p hp2 (x : CyclotomicField p ℚ) / (p : CyclotomicField p ℚ))).re =
      -Real.pi * ∑ σ : CyclotomicField p ℚ →+* ℂ,
        (w σ).im * (‖σ (x : CyclotomicField p ℚ)‖ ^ 2 / (p : ℝ)) := by
    rw [Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hσ : σ ((x : CyclotomicField p ℚ) * cyclotomicConj p hp2 (x : CyclotomicField p ℚ) /
        (p : CyclotomicField p ℚ)) =
        ((‖σ (x : CyclotomicField p ℚ)‖ ^ 2 / (p : ℝ) : ℝ) : ℂ) := by
      rw [map_div₀, map_mul, complexEmbedding_cyclotomicConj, RCLike.star_def, map_natCast,
        Complex.mul_conj']
      push_cast
      rfl
    rw [hσ, show (Real.pi : ℂ) * Complex.I *
          ((w σ : ℂ) * ((‖σ (x : CyclotomicField p ℚ)‖ ^ 2 / (p : ℝ) : ℝ) : ℂ)) =
        (((Real.pi * (‖σ (x : CyclotomicField p ℚ)‖ ^ 2 / (p : ℝ)) : ℝ) : ℂ) *
          (Complex.I * (w σ : ℂ))) by push_cast; ring]
    rw [Complex.re_ofReal_mul, Complex.I_mul_re, UpperHalfPlane.coe_im]
    ring
  rw [hre]
  have hsum_le : y * (∑ σ : CyclotomicField p ℚ →+* ℂ,
        ‖σ (x : CyclotomicField p ℚ)‖ ^ 2 / (p : ℝ)) ≤
      ∑ σ : CyclotomicField p ℚ →+* ℂ,
        (w σ).im * (‖σ (x : CyclotomicField p ℚ)‖ ^ 2 / (p : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun σ _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ σ)) (by positivity)
  have hdiv : ∑ σ : CyclotomicField p ℚ →+* ℂ,
        ‖σ (x : CyclotomicField p ℚ)‖ ^ 2 / (p : ℝ) =
      (∑ σ : CyclotomicField p ℚ →+* ℂ, ‖σ (x : CyclotomicField p ℚ)‖ ^ 2) / (p : ℝ) := by
    rw [Finset.sum_div]
  rw [hdiv] at hsum_le
  calc
    -Real.pi * ∑ σ : CyclotomicField p ℚ →+* ℂ,
        (w σ).im * (‖σ (x : CyclotomicField p ℚ)‖ ^ 2 / (p : ℝ))
      ≤ -Real.pi * (y * ((∑ σ : CyclotomicField p ℚ →+* ℂ,
          ‖σ (x : CyclotomicField p ℚ)‖ ^ 2) / (p : ℝ))) :=
        mul_le_mul_of_nonpos_left hsum_le (by linarith [Real.pi_pos])
    _ = -(Real.pi * y / (p : ℝ)) *
          ∑ σ : CyclotomicField p ℚ →+* ℂ, ‖σ (x : CyclotomicField p ℚ)‖ ^ 2 := by
        ring

/-- Norm-summability of the 1-dimensional cyclotomic theta summand on `𝓞 K`. -/
theorem summable_norm_cyclotomicSingleTerm {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) (z : ℍ) :
    Summable fun x : 𝓞 (CyclotomicField p ℚ) ↦
      ‖Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) *
        ((Algebra.trace ℚ (NumberField.maximalRealSubfield (CyclotomicField p ℚ))
          (cyclotomicSingleNormForm hp2 x) : ℚ) : ℂ))‖ := by
  refine (summable_norm_cyclotomicSingleTerm_general hp2 (fun _ ↦ z)).congr fun x ↦ ?_
  congr 2
  have htr : ((2 * (Algebra.trace ℚ (NumberField.maximalRealSubfield (CyclotomicField p ℚ))
        (cyclotomicSingleNormForm hp2 x) : ℚ) : ℚ) : ℂ) =
      ∑ σ : CyclotomicField p ℚ →+* ℂ, σ ((x : CyclotomicField p ℚ) *
        cyclotomicConj p hp2 (x : CyclotomicField p ℚ) / (p : CyclotomicField p ℚ)) := by
    have h1 := two_mul_trace_maxReal_cyclotomicSingleNormForm hp2 x
    have h2 := trace_eq_sum_embeddings ℂ (K := ℚ) (L := CyclotomicField p ℚ)
      (x := (x : CyclotomicField p ℚ) * cyclotomicConj p hp2 (x : CyclotomicField p ℚ) /
        (p : CyclotomicField p ℚ))
    rw [Fintype.sum_equiv (RingHom.equivRatAlgHom (CyclotomicField p ℚ) ℂ).symm
        (fun σ : CyclotomicField p ℚ →ₐ[ℚ] ℂ ↦ σ _)
        (fun σ : CyclotomicField p ℚ →+* ℂ ↦ σ _) (fun _ ↦ rfl)] at h2
    rw [← h1] at h2
    exact_mod_cast h2
  rw [show 2 * Real.pi * Complex.I * (z : ℂ) *
        ((Algebra.trace ℚ (NumberField.maximalRealSubfield (CyclotomicField p ℚ))
          (cyclotomicSingleNormForm hp2 x) : ℚ) : ℂ) =
      Real.pi * Complex.I * (z : ℂ) *
        ((2 * (Algebra.trace ℚ (NumberField.maximalRealSubfield (CyclotomicField p ℚ))
          (cyclotomicSingleNormForm hp2 x) : ℚ) : ℚ) : ℂ) by push_cast; ring]
  rw [htr, Finset.mul_sum, Finset.mul_sum]
  simp_rw [mul_assoc]

/-- Absolute summability of the 1-dimensional coset theta series `cyclotomicCosetTheta`. -/
theorem summable_cyclotomicCosetTheta {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (j : ZMod p) (z : ℍ) :
    Summable fun x : cyclotomicCoset p j ↦
      Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) *
        ((Algebra.trace ℚ (NumberField.maximalRealSubfield (CyclotomicField p ℚ))
          (cyclotomicSingleNormForm hp2 x.1) : ℚ) : ℂ)) :=
  ((summable_norm_cyclotomicSingleTerm hp2 z).subtype _).of_norm

/-- Absolute summability of the 1-dimensional cyclotomic lattice theta series
`cyclotomicThetaLattice`. -/
theorem summable_cyclotomicThetaLattice {p n : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (C : TauCeti.LinearCode (ZMod p) (Fin n)) (z : ℍ) :
    Summable fun x : cyclotomicCodeLattice p C ↦
      Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) *
        ((Algebra.trace ℚ (NumberField.maximalRealSubfield (CyclotomicField p ℚ))
          (cyclotomicNormForm hp2 x.1) : ℚ) : ℂ)) := by
  have hprod := TauCeti.summable_norm_prod_of_summable_norm
    (ι := Fin n) (fun _ ↦ summable_norm_cyclotomicSingleTerm hp2 z)
  refine ((hprod.subtype _).of_norm).congr fun x ↦ ?_
  rw [cyclotomicNormForm_eq_sum, map_sum, Rat.cast_sum, Finset.mul_sum, Complex.exp_sum]

private theorem cyclotomic_theta_factorization {p n : ℕ} [Fact p.Prime]
    (C : TauCeti.LinearCode (ZMod p) (Fin n))
    (term : 𝓞 (CyclotomicField p ℚ) → ℂ)
    (hterm : Summable fun x : 𝓞 (CyclotomicField p ℚ) ↦ ‖term x‖) :
    ∑' x : cyclotomicCodeLattice p C, ∏ i : Fin n, term (x.1 i) =
      completeWeightEnum C (fun j ↦ ∑' y : cyclotomicCoset p j, term y.1) := by
  classical
  have hprod_norm : Summable fun x : Fin n → 𝓞 (CyclotomicField p ℚ) ↦ ‖∏ i : Fin n, term (x i)‖ :=
    TauCeti.summable_norm_prod_of_summable_norm (ι := Fin n) (fun _ ↦ hterm)
  have hprod : Summable fun x : Fin n → 𝓞 (CyclotomicField p ℚ) ↦ ∏ i : Fin n, term (x i) :=
    hprod_norm.of_norm
  let e : (c : C) × {x : Fin n → 𝓞 (CyclotomicField p ℚ) // cyclotomicRed p n x = c.1} ≃
      cyclotomicCodeLattice p C :=
    { toFun := fun ⟨c, x⟩ ↦ ⟨x.1, by rw [mem_cyclotomicCodeLattice_iff, x.2]; exact c.2⟩
      invFun := fun x ↦ ⟨⟨cyclotomicRed p n x.1, x.2⟩, ⟨x.1, rfl⟩⟩
      left_inv := fun ⟨⟨_, _⟩, ⟨_, rfl⟩⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have he_sum : Summable fun q :
      (c : C) × {x : Fin n → 𝓞 (CyclotomicField p ℚ) // cyclotomicRed p n x = c.1} ↦
      ∏ i : Fin n, term (q.2.1 i) :=
    (e.summable_iff).mpr (hprod.subtype _)
  rw [← e.tsum_eq]
  change ∑' q : (c : C) × {x : Fin n → 𝓞 (CyclotomicField p ℚ) // cyclotomicRed p n x = c.1},
    ∏ i : Fin n, term (q.2.1 i) = _
  rw [he_sum.tsum_sigma]
  have hC_eq : ∑ c : C, ∑' x :
        {x : Fin n → 𝓞 (CyclotomicField p ℚ) // cyclotomicRed p n x = c.1},
        ∏ i : Fin n, term (x.1 i) =
      ∑ c ∈ (Set.toFinite (C : Set (Fin n → ZMod p))).toFinset,
        ∑' x : {x : Fin n → 𝓞 (CyclotomicField p ℚ) // cyclotomicRed p n x = c},
          ∏ i : Fin n, term (x.1 i) := by
    let s := (Set.toFinite (C : Set (Fin n → ZMod p))).toFinset
    have hs : ∀ x, x ∈ s ↔ x ∈ C := fun _ ↦ Set.Finite.mem_toFinset _
    rw [← Finset.sum_coe_sort s]
    refine Fintype.sum_bijective (fun c : C ↦ (⟨c.1, (hs c.1).mpr c.2⟩ : s))
      ⟨fun a b h ↦ Subtype.ext (Subtype.mk.inj h),
       fun ⟨x, hx⟩ ↦ ⟨⟨x, (hs x).mp hx⟩, rfl⟩⟩ _ _ fun _ ↦ rfl
  rw [tsum_fintype, hC_eq, completeWeightEnum_def]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  let f : Fin n → 𝓞 (CyclotomicField p ℚ) → ℂ := fun i y ↦
    if y ∈ cyclotomicCoset p (c i) then term y else 0
  have hf_norm : ∀ i, Summable fun y : 𝓞 (CyclotomicField p ℚ) ↦ ‖f i y‖ := fun i ↦ by
    refine Summable.of_nonneg_of_le (fun y ↦ norm_nonneg (f i y)) (fun y ↦ ?_) hterm
    dsimp [f]
    split_ifs
    · exact le_rfl
    · rw [norm_zero]
      exact norm_nonneg _
  have hfib : (∑' x : {x : Fin n → 𝓞 (CyclotomicField p ℚ) // cyclotomicRed p n x = c},
        ∏ i : Fin n, term (x.1 i)) =
      ∑' x : Fin n → 𝓞 (CyclotomicField p ℚ), ∏ i : Fin n, f i (x i) := by
    let g : {y : Fin n → 𝓞 (CyclotomicField p ℚ) // cyclotomicRed p n y = c} → ℂ :=
      fun y ↦ ∏ i : Fin n, term (y.1 i)
    refine (tsum_eq_tsum_of_ne_zero_bij (β := Fin n → 𝓞 (CyclotomicField p ℚ))
      (fun x : Function.support g ↦ x.val.val)
      (fun a b h ↦ Subtype.ext (Subtype.ext h)) ?_ ?_).symm
    · intro x hx
      rw [Function.mem_support] at hx
      have hmem : ∀ i, x i ∈ cyclotomicCoset p (c i) := by
        intro i
        by_contra hi
        exact hx (Finset.prod_eq_zero (Finset.mem_univ i)
          (ite_eq_right_iff.mpr fun h ↦ absurd h hi))
      have hred : cyclotomicRed p n x = c := (cyclotomicRed_eq_iff x c).mpr hmem
      refine ⟨⟨⟨x, hred⟩, ?_⟩, rfl⟩
      rw [Function.mem_support]
      intro hzero
      apply hx
      convert hzero using 1
      exact Finset.prod_congr rfl fun i _ ↦
        ite_eq_left_iff.mpr fun h ↦ absurd (hmem i) h
    · intro x
      have hmem : ∀ i, x.val.val i ∈ cyclotomicCoset p (c i) :=
        (cyclotomicRed_eq_iff x.val.val c).mp x.val.2
      exact Finset.prod_congr rfl fun i _ ↦
        ite_eq_left_iff.mpr fun h ↦ absurd (hmem i) h
  rw [hfib, ← TauCeti.prod_tsum_of_summable_norm hf_norm]
  have hfactor : ∀ i : Fin n,
      (∑' y : 𝓞 (CyclotomicField p ℚ), f i y) =
        ∑' y : cyclotomicCoset p (c i), term y.1 := fun i ↦ by
    rw [tsum_subtype (cyclotomicCoset p (c i)) term]
    rfl
  simp_rw [hfactor]
  rw [← Finset.prod_fiberwise' (Finset.univ : Finset (Fin n)) c
    (fun j ↦ ∑' y : cyclotomicCoset p j, term y.1)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Finset.prod_const, symbolWeight_def]

/-- Factorization of `cyclotomicThetaLattice` as `completeWeightEnum C` evaluated at the
1-dimensional coset theta functions (`main.tex:161, 698-720`). -/
theorem cyclotomicThetaLattice_eq_completeWeightEnum {p n : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (C : TauCeti.LinearCode (ZMod p) (Fin n)) (z : ℍ) :
    cyclotomicThetaLattice hp2 C z =
      completeWeightEnum C (fun j ↦ cyclotomicCosetTheta hp2 j z) := by
  let term : 𝓞 (CyclotomicField p ℚ) → ℂ := fun x ↦
    Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) *
      ((Algebra.trace ℚ (NumberField.maximalRealSubfield (CyclotomicField p ℚ))
        (cyclotomicSingleNormForm hp2 x) : ℚ) : ℂ))
  have hlat : cyclotomicThetaLattice hp2 C z =
      ∑' x : cyclotomicCodeLattice p C, ∏ i : Fin n, term (x.1 i) := by
    rw [cyclotomicThetaLattice_def]
    refine tsum_congr fun x ↦ ?_
    simp_rw [term, cyclotomicNormForm_eq_sum, map_sum, Rat.cast_sum, Finset.mul_sum,
      Complex.exp_sum]
  rw [hlat]
  exact cyclotomic_theta_factorization C term (summable_norm_cyclotomicSingleTerm hp2 z)

/-- The 1-dimensional cyclotomic theta identity for self-orthogonal codes `C ≤ dualCode C`
(`main.tex:159-162`). -/
theorem theorem4_cyclotomic_theta_eq_completeWeightEnum {p n : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (C : TauCeti.LinearCode (ZMod p) (Fin n)) (_hC : IsSelfOrthogonal C) (z : ℍ) :
    cyclotomicThetaLattice hp2 C z =
      completeWeightEnum C (fun j ↦ cyclotomicCosetTheta hp2 j z) :=
  cyclotomicThetaLattice_eq_completeWeightEnum hp2 C z

/-- When `C ≤ dualCode C`, `cyclotomicThetaLattice C` is invariant under `z ↦ z + 1` because
`Tr_{K⁺/ℚ}(x x̄ / p) ∈ ℤ` for all `x ∈ Γ_C`. -/
theorem cyclotomicThetaLattice_vadd_one {p n : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    {C : TauCeti.LinearCode (ZMod p) (Fin n)} (hC : IsSelfOrthogonal C) (z : ℍ) :
    cyclotomicThetaLattice hp2 C ((1 : ℝ) +ᵥ z) = cyclotomicThetaLattice hp2 C z := by
  rw [cyclotomicThetaLattice_def, cyclotomicThetaLattice_def]
  refine tsum_congr fun x ↦ ?_
  obtain ⟨m, hm⟩ := trace_maxReal_cyclotomicNormForm_mem_int_of_isSelfOrthogonal hp2 hC x.2
  rw [hm]
  push_cast
  have hadd : 2 * Real.pi * Complex.I * (((1 : ℝ) +ᵥ z : ℍ) : ℂ) * (m : ℂ) =
      (m : ℂ) * (2 * Real.pi * Complex.I) + 2 * Real.pi * Complex.I * (z : ℂ) * (m : ℂ) := by
    simp [UpperHalfPlane.coe_vadd]
    ring
  rw [hadd, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]

end CyclotomicTheta1D

section CyclotomicMultiTheta

/-- Number of complex embeddings `CyclotomicField p ℚ →+* ℂ` is `p - 1` (`main.tex:680, 725`). -/
theorem card_cyclotomic_embeddings (p : ℕ) [hp : Fact p.Prime] :
    Fintype.card (CyclotomicField p ℚ →+* ℂ) = p - 1 := by
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  rw [NumberField.Embeddings.card (CyclotomicField p ℚ) ℂ,
    IsCyclotomicExtension.finrank (CyclotomicField p ℚ)
      (Polynomial.cyclotomic.irreducible_rat hp.out.pos),
    Nat.totient_prime hp.out]

/-- The twisted trace `Tr_{K/ℚ}(z x ȳ / p) = ∑ σ, z σ * σ(x ȳ / p)` for `z : (K →+* ℂ) → ℍ`
and `x, y : Fin n → 𝓞 K` (`main.tex:725`). -/
noncomputable def cyclotomicTwistedTrace {p n : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (z : (CyclotomicField p ℚ →+* ℂ) → ℍ)
    (x y : Fin n → 𝓞 (CyclotomicField p ℚ)) : ℂ :=
  ∑ σ : CyclotomicField p ℚ →+* ℂ,
    (z σ : ℂ) * σ (cyclotomicInner hp2 x y / (p : CyclotomicField p ℚ))

/-- Single-coordinate twisted trace `∑ σ, z σ * σ(x ȳ / p)` for `x, y : 𝓞 K`. -/
noncomputable def cyclotomicSingleTwistedTrace {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (z : (CyclotomicField p ℚ →+* ℂ) → ℍ)
    (x y : 𝓞 (CyclotomicField p ℚ)) : ℂ :=
  ∑ σ : CyclotomicField p ℚ →+* ℂ,
    (z σ : ℂ) * σ ((x : CyclotomicField p ℚ) *
      cyclotomicConj p hp2 (y : CyclotomicField p ℚ) / (p : CyclotomicField p ℚ))

theorem cyclotomicTwistedTrace_eq_sum {p n : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (z : (CyclotomicField p ℚ →+* ℂ) → ℍ)
    (x y : Fin n → 𝓞 (CyclotomicField p ℚ)) :
    cyclotomicTwistedTrace hp2 z x y =
      ∑ i : Fin n, cyclotomicSingleTwistedTrace hp2 z (x i) (y i) := by
  simp only [cyclotomicTwistedTrace, cyclotomicSingleTwistedTrace, cyclotomicInner_def,
    Finset.sum_div, map_sum, Finset.mul_sum]
  exact Finset.sum_comm

/-- Multivariable coset theta function
`θ_j(z) = ∑_{x ∈ 𝔓 + j} exp(π i Tr_{K/ℚ}(z x x̄ / p))` (`main.tex:729`). -/
noncomputable def cyclotomicMultiCosetTheta {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (j : ZMod p) (z : (CyclotomicField p ℚ →+* ℂ) → ℍ) : ℂ :=
  ∑' x : cyclotomicCoset p j,
    Complex.exp (Real.pi * Complex.I * cyclotomicSingleTwistedTrace hp2 z x.1 x.1)

theorem cyclotomicMultiCosetTheta_def {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (j : ZMod p) (z : (CyclotomicField p ℚ →+* ℂ) → ℍ) :
    cyclotomicMultiCosetTheta hp2 j z =
      ∑' x : cyclotomicCoset p j,
        Complex.exp (Real.pi * Complex.I * cyclotomicSingleTwistedTrace hp2 z x.1 x.1) := by
  rfl

/-- Multivariable lattice theta function
`θ_{Γ_C}(z) = ∑_{x ∈ Γ_C} exp(π i Tr_{K/ℚ}(z x x̄ / p))` (`main.tex:733`). -/
noncomputable def cyclotomicMultiThetaLattice {p n : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (C : TauCeti.LinearCode (ZMod p) (Fin n))
    (z : (CyclotomicField p ℚ →+* ℂ) → ℍ) : ℂ :=
  ∑' x : cyclotomicCodeLattice p C,
    Complex.exp (Real.pi * Complex.I * cyclotomicTwistedTrace hp2 z x.1 x.1)

theorem cyclotomicMultiThetaLattice_def {p n : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (C : TauCeti.LinearCode (ZMod p) (Fin n))
    (z : (CyclotomicField p ℚ →+* ℂ) → ℍ) :
    cyclotomicMultiThetaLattice hp2 C z =
      ∑' x : cyclotomicCodeLattice p C,
        Complex.exp (Real.pi * Complex.I * cyclotomicTwistedTrace hp2 z x.1 x.1) := by
  rfl

/-- Absolute summability of the multivariable coset theta series `cyclotomicMultiCosetTheta`. -/
theorem summable_cyclotomicMultiCosetTheta {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (j : ZMod p) (z : (CyclotomicField p ℚ →+* ℂ) → ℍ) :
    Summable fun x : cyclotomicCoset p j ↦
      Complex.exp (Real.pi * Complex.I * cyclotomicSingleTwistedTrace hp2 z x.1 x.1) :=
  ((summable_norm_cyclotomicSingleTerm_general hp2 z).subtype _).of_norm

/-- Absolute summability of the multivariable lattice theta series
`cyclotomicMultiThetaLattice`. -/
theorem summable_cyclotomicMultiThetaLattice {p n : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (C : TauCeti.LinearCode (ZMod p) (Fin n))
    (z : (CyclotomicField p ℚ →+* ℂ) → ℍ) :
    Summable fun x : cyclotomicCodeLattice p C ↦
      Complex.exp (Real.pi * Complex.I * cyclotomicTwistedTrace hp2 z x.1 x.1) := by
  have hprod := TauCeti.summable_norm_prod_of_summable_norm
    (ι := Fin n) (fun _ ↦ summable_norm_cyclotomicSingleTerm_general hp2 z)
  refine ((hprod.subtype _).of_norm).congr fun x ↦ ?_
  rw [cyclotomicTwistedTrace_eq_sum, Finset.mul_sum, Complex.exp_sum]
  dsimp [cyclotomicSingleTwistedTrace]

/-- Multivariable factorization `θ_{Γ_C}(z) = W_C(θ_0(z), ..., θ_{p-1}(z))` for any linear
code `C` (`main.tex:737`). -/
theorem cyclotomicMultiThetaLattice_eq_completeWeightEnum {p n : ℕ} [Fact p.Prime]
    (hp2 : 2 < p) (C : TauCeti.LinearCode (ZMod p) (Fin n))
    (z : (CyclotomicField p ℚ →+* ℂ) → ℍ) :
    cyclotomicMultiThetaLattice hp2 C z =
      completeWeightEnum C (fun j ↦ cyclotomicMultiCosetTheta hp2 j z) := by
  let term : 𝓞 (CyclotomicField p ℚ) → ℂ := fun x ↦
    Complex.exp (Real.pi * Complex.I * cyclotomicSingleTwistedTrace hp2 z x x)
  have hlat : cyclotomicMultiThetaLattice hp2 C z =
      ∑' x : cyclotomicCodeLattice p C, ∏ i : Fin n, term (x.1 i) := by
    rw [cyclotomicMultiThetaLattice_def]
    refine tsum_congr fun x ↦ ?_
    simp_rw [term, cyclotomicTwistedTrace_eq_sum, Finset.mul_sum, Complex.exp_sum]
  rw [hlat]
  exact cyclotomic_theta_factorization C term (summable_norm_cyclotomicSingleTerm_general hp2 z)

/-- Higher-dimensional cyclotomic theta identity `(5.1)` (`main.tex:737`). -/
theorem theorem5_1_cyclotomic_multiTheta {p n : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (C : TauCeti.LinearCode (ZMod p) (Fin n)) (_hC : IsSelfOrthogonal C)
    (z : (CyclotomicField p ℚ →+* ℂ) → ℍ) :
    cyclotomicMultiThetaLattice hp2 C z =
      completeWeightEnum C (fun j ↦ cyclotomicMultiCosetTheta hp2 j z) :=
  cyclotomicMultiThetaLattice_eq_completeWeightEnum hp2 C z

/-- Higher-dimensional cyclotomic theta identity `(5.1)` indexed by `Fin (p - 1) → ℍ` via an
enumeration `e : Fin (p - 1) ≃ (CyclotomicField p ℚ →+* ℂ)`. -/
theorem theorem5_1_cyclotomic_multiTheta_fin {p n : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (C : TauCeti.LinearCode (ZMod p) (Fin n)) (hC : IsSelfOrthogonal C)
    (e : Fin (p - 1) ≃ (CyclotomicField p ℚ →+* ℂ)) (z : Fin (p - 1) → ℍ) :
    cyclotomicMultiThetaLattice hp2 C (z ∘ e.symm) =
      completeWeightEnum C (fun j ↦ cyclotomicMultiCosetTheta hp2 j (z ∘ e.symm)) :=
  theorem5_1_cyclotomic_multiTheta hp2 C hC (z ∘ e.symm)

theorem cyclotomicMultiCosetTheta_const {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (j : ZMod p) (z₀ : ℍ) :
    cyclotomicMultiCosetTheta hp2 j (fun _ ↦ z₀) = cyclotomicCosetTheta hp2 j z₀ := by
  rw [cyclotomicMultiCosetTheta_def, cyclotomicCosetTheta_def]
  refine tsum_congr fun x ↦ ?_
  congr 1
  have h1 := two_mul_trace_maxReal_cyclotomicSingleNormForm hp2 x.1
  have h2 := trace_eq_sum_embeddings ℂ (K := ℚ) (L := CyclotomicField p ℚ)
    (x := (x.1 : CyclotomicField p ℚ) * cyclotomicConj p hp2 (x.1 : CyclotomicField p ℚ) /
      (p : CyclotomicField p ℚ))
  rw [Fintype.sum_equiv (RingHom.equivRatAlgHom (CyclotomicField p ℚ) ℂ).symm
      (fun σ : CyclotomicField p ℚ →ₐ[ℚ] ℂ ↦ σ _)
      (fun σ : CyclotomicField p ℚ →+* ℂ ↦ σ _) (fun _ ↦ rfl)] at h2
  rw [← h1] at h2
  have h2c : ((2 * (Algebra.trace ℚ (NumberField.maximalRealSubfield (CyclotomicField p ℚ))
        (cyclotomicSingleNormForm hp2 x.1) : ℚ) : ℚ) : ℂ) =
      ∑ σ : CyclotomicField p ℚ →+* ℂ, σ ((x.1 : CyclotomicField p ℚ) *
        cyclotomicConj p hp2 (x.1 : CyclotomicField p ℚ) / (p : CyclotomicField p ℚ)) := by
    exact_mod_cast h2
  simp only [cyclotomicSingleTwistedTrace, ← Finset.mul_sum, ← h2c]
  push_cast
  ring

theorem cyclotomicMultiThetaLattice_const {p n : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (C : TauCeti.LinearCode (ZMod p) (Fin n)) (z₀ : ℍ) :
    cyclotomicMultiThetaLattice hp2 C (fun _ ↦ z₀) = cyclotomicThetaLattice hp2 C z₀ := by
  rw [cyclotomicMultiThetaLattice_eq_completeWeightEnum,
    cyclotomicThetaLattice_eq_completeWeightEnum]
  simp_rw [cyclotomicMultiCosetTheta_const]

/-- Number of embeddings `K⁺ →+* ℂ` of the maximal real subfield is `(p - 1) / 2`
(`main.tex:740`). -/
theorem card_cyclotomic_maxReal_embeddings (p : ℕ) [hp : Fact p.Prime] (hp2 : 2 < p) :
    Fintype.card (NumberField.maximalRealSubfield (CyclotomicField p ℚ) →+* ℂ) =
      (p - 1) / 2 := by
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  have : NumberField.IsCMField (CyclotomicField p ℚ) := isCMField_cyclotomicField p hp2
  have hmul := Module.finrank_mul_finrank ℚ
    (NumberField.maximalRealSubfield (CyclotomicField p ℚ)) (CyclotomicField p ℚ)
  have hK : Module.finrank ℚ (CyclotomicField p ℚ) = p - 1 := by
    rw [IsCyclotomicExtension.finrank (CyclotomicField p ℚ)
        (Polynomial.cyclotomic.irreducible_rat hp.out.pos),
      Nat.totient_prime hp.out]
  rw [Algebra.IsQuadraticExtension.finrank_eq_two
      (NumberField.maximalRealSubfield (CyclotomicField p ℚ)) (CyclotomicField p ℚ), hK] at hmul
  rw [NumberField.Embeddings.card
      (NumberField.maximalRealSubfield (CyclotomicField p ℚ)) ℂ,
    show Module.finrank ℚ (NumberField.maximalRealSubfield (CyclotomicField p ℚ)) =
      (p - 1) / 2 by omega]

/-- The twisted real trace `Tr_{K⁺/ℚ}(zReal u) = ∑ τ : K⁺ →+* ℂ, zReal τ * τ u` for
`zReal : (K⁺ →+* ℂ) → ℍ` and `u : K⁺` (`main.tex:729, 740`). -/
noncomputable def cyclotomicRealTwistedTrace {p : ℕ} (_hp2 : 2 < p)
    (zReal : (NumberField.maximalRealSubfield (CyclotomicField p ℚ) →+* ℂ) → ℍ)
    (u : NumberField.maximalRealSubfield (CyclotomicField p ℚ)) : ℂ :=
  ∑ τ : NumberField.maximalRealSubfield (CyclotomicField p ℚ) →+* ℂ, (zReal τ : ℂ) * τ u

private theorem sum_embeddings_over_maxReal {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (f : (CyclotomicField p ℚ →+* ℂ) → ℂ)
    (hf : ∀ σ : CyclotomicField p ℚ →+* ℂ,
      f (NumberField.ComplexEmbedding.conjugate σ) = f σ)
    (u : NumberField.maximalRealSubfield (CyclotomicField p ℚ))
    (g : (NumberField.maximalRealSubfield (CyclotomicField p ℚ) →+* ℂ) → ℂ)
    (hg : ∀ σ : CyclotomicField p ℚ →+* ℂ,
      f σ = g (σ.comp (algebraMap (NumberField.maximalRealSubfield (CyclotomicField p ℚ))
        (CyclotomicField p ℚ)))) :
    ∑ σ : CyclotomicField p ℚ →+* ℂ,
      f σ * σ (u : CyclotomicField p ℚ) =
      2 * ∑ τ : NumberField.maximalRealSubfield (CyclotomicField p ℚ) →+* ℂ, g τ * τ u := by
  classical
  have : NumberField.IsCMField (CyclotomicField p ℚ) := isCMField_cyclotomicField p hp2
  let res : (CyclotomicField p ℚ →+* ℂ) →
      (NumberField.maximalRealSubfield (CyclotomicField p ℚ) →+* ℂ) :=
    fun σ ↦ σ.comp (algebraMap (NumberField.maximalRealSubfield (CyclotomicField p ℚ))
      (CyclotomicField p ℚ))
  rw [← Finset.sum_fiberwise (Finset.univ : Finset (CyclotomicField p ℚ →+* ℂ)) res
      (fun σ ↦ f σ * σ (u : CyclotomicField p ℚ)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  let σ₀ : CyclotomicField p ℚ →+* ℂ :=
    NumberField.ComplexEmbedding.lift (CyclotomicField p ℚ) τ
  have hres0 : res σ₀ = τ :=
    NumberField.ComplexEmbedding.lift_comp_algebraMap (CyclotomicField p ℚ) τ
  have hres_conj : res (NumberField.ComplexEmbedding.conjugate σ₀) = τ := by
    ext a
    simp only [res, RingHom.coe_comp, Function.comp_apply,
      NumberField.ComplexEmbedding.conjugate_coe_eq]
    have hreal : star (σ₀ (algebraMap (NumberField.maximalRealSubfield (CyclotomicField p ℚ))
          (CyclotomicField p ℚ) a)) =
        σ₀ (algebraMap (NumberField.maximalRealSubfield (CyclotomicField p ℚ))
          (CyclotomicField p ℚ) a) := by
      have hr := NumberField.IsTotallyReal.complexEmbedding_isReal
        (σ₀.comp (algebraMap (NumberField.maximalRealSubfield (CyclotomicField p ℚ))
          (CyclotomicField p ℚ)))
      exact RingHom.congr_fun hr a
    rw [RCLike.star_def] at hreal
    rw [hreal, ← hres0]
    rfl
  have hne : NumberField.ComplexEmbedding.conjugate σ₀ ≠ σ₀ := by
    intro h
    exact NumberField.IsTotallyComplex.complexEmbedding_not_isReal σ₀
      (NumberField.ComplexEmbedding.isReal_iff.mpr h)
  have hfib : (Finset.univ.filter fun σ : CyclotomicField p ℚ →+* ℂ ↦ res σ = τ) =
      {σ₀, NumberField.ComplexEmbedding.conjugate σ₀} := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hσ
      have heq : σ₀.comp (algebraMap (NumberField.maximalRealSubfield (CyclotomicField p ℚ))
            (CyclotomicField p ℚ)) =
          σ.comp (algebraMap (NumberField.maximalRealSubfield (CyclotomicField p ℚ))
            (CyclotomicField p ℚ)) :=
        hres0.trans hσ.symm
      obtain ⟨g, hg_eq⟩ :=
        NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq σ₀ σ heq
      have hmem : g.symm ∈
          Subgroup.zpowers (NumberField.IsCMField.complexConj (CyclotomicField p ℚ)) := by
        rw [NumberField.IsCMField.zpowers_complexConj_eq_top]
        trivial
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hmem
      have hord : orderOf (NumberField.IsCMField.complexConj (CyclotomicField p ℚ)) = 2 :=
        NumberField.IsCMField.orderOf_complexConj (CyclotomicField p ℚ)
      have hpow : NumberField.IsCMField.complexConj (CyclotomicField p ℚ) ^ m =
          NumberField.IsCMField.complexConj (CyclotomicField p ℚ) ^ (m % 2) := by
        conv_lhs => rw [← Int.emod_add_mul_ediv m 2]
        rw [zpow_add, zpow_mul]
        norm_cast
        rw [← hord, pow_orderOf_eq_one, one_zpow, mul_one]
      have hg2 : g.symm = 1 ∨
          g.symm = NumberField.IsCMField.complexConj (CyclotomicField p ℚ) := by
        rw [← hm, hpow]
        have hmod : m % 2 = 0 ∨ m % 2 = 1 := by omega
        rcases hmod with h0 | h1
        · left; simp [h0]
        · right; simp [h1]
      rcases hg2 with h1 | h2
      · left
        rw [← hg_eq, h1]
        rfl
      · right
        rw [← hg_eq, h2]
        ext x
        simp [NumberField.IsCMField.complexEmbedding_complexConj]
    · rintro (rfl | rfl)
      · exact hres0
      · exact hres_conj
  rw [hfib, Finset.sum_pair hne.symm]
  have hσ₀_u : σ₀ (u : CyclotomicField p ℚ) = τ u := by
    change σ₀ (algebraMap (NumberField.maximalRealSubfield (CyclotomicField p ℚ))
      (CyclotomicField p ℚ) u) = τ u
    exact RingHom.congr_fun hres0 u
  have hc_u : (NumberField.ComplexEmbedding.conjugate σ₀) (u : CyclotomicField p ℚ) = τ u := by
    change (NumberField.ComplexEmbedding.conjugate σ₀)
      (algebraMap (NumberField.maximalRealSubfield (CyclotomicField p ℚ))
        (CyclotomicField p ℚ) u) = τ u
    exact RingHom.congr_fun hres_conj u
  have hf0 : f σ₀ = g τ := by
    rw [hg σ₀]
    exact congrArg g hres0
  have hf1 : f (NumberField.ComplexEmbedding.conjugate σ₀) = g τ := by
    rw [hf σ₀, hf0]
  rw [hf0, hf1, hσ₀_u, hc_u, two_mul]

/-- Comparison lemma for conjugate-symmetric parameters `z : (K →+* ℂ) → ℍ` (`main.tex:729, 733`):
when `z (conjugate σ) = z σ` for every embedding `σ`, `π i Tr_{K/ℚ}(z x x̄ / p)` equals
`2 π i Tr_{K⁺/ℚ}(zReal (x x̄ / p))` where `zReal τ = z (ComplexEmbedding.lift K τ)`. -/
theorem pi_mul_I_mul_twistedTrace_eq_two_mul_realTwistedTrace_of_conj_symm {p n : ℕ}
    [Fact p.Prime] (hp2 : 2 < p) (z : (CyclotomicField p ℚ →+* ℂ) → ℍ)
    (hz : ∀ σ : CyclotomicField p ℚ →+* ℂ,
      z (NumberField.ComplexEmbedding.conjugate σ) = z σ)
    (x : Fin n → 𝓞 (CyclotomicField p ℚ)) :
    let zReal : (NumberField.maximalRealSubfield (CyclotomicField p ℚ) →+* ℂ) → ℍ :=
      fun τ ↦ z (NumberField.ComplexEmbedding.lift (CyclotomicField p ℚ) τ)
    Real.pi * Complex.I * cyclotomicTwistedTrace hp2 z x x =
      2 * Real.pi * Complex.I *
        cyclotomicRealTwistedTrace hp2 zReal (cyclotomicNormForm hp2 x) := by
  have : NumberField.IsCMField (CyclotomicField p ℚ) := isCMField_cyclotomicField p hp2
  dsimp only
  let zReal : (NumberField.maximalRealSubfield (CyclotomicField p ℚ) →+* ℂ) → ℍ :=
    fun τ ↦ z (NumberField.ComplexEmbedding.lift (CyclotomicField p ℚ) τ)
  have hsum := sum_embeddings_over_maxReal hp2 (fun σ ↦ (z σ : ℂ))
    (fun σ ↦ by simp [hz σ]) (cyclotomicNormForm hp2 x) (fun τ ↦ (zReal τ : ℂ))
    (fun σ ↦ by
      let τ : NumberField.maximalRealSubfield (CyclotomicField p ℚ) →+* ℂ :=
        σ.comp (algebraMap (NumberField.maximalRealSubfield (CyclotomicField p ℚ))
          (CyclotomicField p ℚ))
      let σ₀ : CyclotomicField p ℚ →+* ℂ :=
        NumberField.ComplexEmbedding.lift (CyclotomicField p ℚ) τ
      have hres0 : σ₀.comp (algebraMap (NumberField.maximalRealSubfield (CyclotomicField p ℚ))
            (CyclotomicField p ℚ)) =
          σ.comp (algebraMap (NumberField.maximalRealSubfield (CyclotomicField p ℚ))
            (CyclotomicField p ℚ)) :=
        NumberField.ComplexEmbedding.lift_comp_algebraMap (CyclotomicField p ℚ) τ
      obtain ⟨g, hg⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq σ₀ σ hres0
      have hmem : g.symm ∈
          Subgroup.zpowers (NumberField.IsCMField.complexConj (CyclotomicField p ℚ)) := by
        rw [NumberField.IsCMField.zpowers_complexConj_eq_top]
        trivial
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hmem
      have hord : orderOf (NumberField.IsCMField.complexConj (CyclotomicField p ℚ)) = 2 :=
        NumberField.IsCMField.orderOf_complexConj (CyclotomicField p ℚ)
      have hpow : NumberField.IsCMField.complexConj (CyclotomicField p ℚ) ^ m =
          NumberField.IsCMField.complexConj (CyclotomicField p ℚ) ^ (m % 2) := by
        conv_lhs => rw [← Int.emod_add_mul_ediv m 2]
        rw [zpow_add, zpow_mul]
        norm_cast
        rw [← hord, pow_orderOf_eq_one, one_zpow, mul_one]
      have hg2 : g.symm = 1 ∨
          g.symm = NumberField.IsCMField.complexConj (CyclotomicField p ℚ) := by
        rw [← hm, hpow]
        have hmod : m % 2 = 0 ∨ m % 2 = 1 := by omega
        rcases hmod with h0 | h1
        · left; simp [h0]
        · right; simp [h1]
      have hz_rhs : zReal (σ.comp
          (algebraMap (NumberField.maximalRealSubfield (CyclotomicField p ℚ))
            (CyclotomicField p ℚ))) = z σ₀ := rfl
      rcases hg2 with h1 | h2
      · have hσ : σ = σ₀ := by rw [← hg, h1]; rfl
        have hz_lhs : z σ = z σ₀ := by rw [hσ]
        rw [hz_lhs, hz_rhs]
      · have hσ : σ = NumberField.ComplexEmbedding.conjugate σ₀ := by
          rw [← hg, h2]
          ext a
          simp [NumberField.IsCMField.complexEmbedding_complexConj]
        have hz_lhs : z σ = z σ₀ := by rw [hσ, hz σ₀]
        rw [hz_lhs, hz_rhs])
  have htr : cyclotomicTwistedTrace hp2 z x x =
      ∑ σ : CyclotomicField p ℚ →+* ℂ,
        (z σ : ℂ) * σ ((cyclotomicNormForm hp2 x :
          NumberField.maximalRealSubfield (CyclotomicField p ℚ)) : CyclotomicField p ℚ) := rfl
  rw [htr, hsum]
  dsimp [cyclotomicRealTwistedTrace]
  ring

/-- Conversely, for `zReal : (K⁺ →+* ℂ) → ℍ` lifted to `z σ = zReal (σ|_{K⁺})`, both coset theta
functions agree (`main.tex:729`). -/
theorem cyclotomicMultiCosetTheta_lift_maxReal {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (j : ZMod p)
    (zReal : (NumberField.maximalRealSubfield (CyclotomicField p ℚ) →+* ℂ) → ℍ) :
    let z : (CyclotomicField p ℚ →+* ℂ) → ℍ :=
      fun σ ↦ zReal (σ.comp (algebraMap (NumberField.maximalRealSubfield (CyclotomicField p ℚ))
        (CyclotomicField p ℚ)))
    cyclotomicMultiCosetTheta hp2 j z =
      ∑' x : cyclotomicCoset p j,
        Complex.exp (2 * Real.pi * Complex.I *
          cyclotomicRealTwistedTrace hp2 zReal (cyclotomicSingleNormForm hp2 x.1)) := by
  dsimp only
  rw [cyclotomicMultiCosetTheta_def]
  refine tsum_congr fun x ↦ ?_
  congr 1
  have hsum := sum_embeddings_over_maxReal hp2
    (fun σ ↦ (zReal (σ.comp (algebraMap (NumberField.maximalRealSubfield (CyclotomicField p ℚ))
      (CyclotomicField p ℚ))) : ℂ))
    (fun σ ↦ by
      have hr := NumberField.IsTotallyReal.complexEmbedding_isReal
        (σ.comp (algebraMap (NumberField.maximalRealSubfield (CyclotomicField p ℚ))
          (CyclotomicField p ℚ)))
      have heq : (NumberField.ComplexEmbedding.conjugate σ).comp
          (algebraMap (NumberField.maximalRealSubfield (CyclotomicField p ℚ))
            (CyclotomicField p ℚ)) =
          σ.comp (algebraMap (NumberField.maximalRealSubfield (CyclotomicField p ℚ))
            (CyclotomicField p ℚ)) := by
        ext a
        exact RingHom.congr_fun hr a
      rw [heq])
    (cyclotomicSingleNormForm hp2 x.1) (fun τ ↦ (zReal τ : ℂ)) (fun _ ↦ rfl)
  change Real.pi * Complex.I *
      ∑ σ : CyclotomicField p ℚ →+* ℂ,
        (zReal (σ.comp (algebraMap (NumberField.maximalRealSubfield (CyclotomicField p ℚ))
          (CyclotomicField p ℚ))) : ℂ) *
          σ (cyclotomicSingleNormForm hp2 x.1 : CyclotomicField p ℚ) = _
  rw [hsum]
  dsimp [cyclotomicRealTwistedTrace]
  ring

/-- For `zReal : (K⁺ →+* ℂ) → ℍ` lifted to `z σ = zReal (σ|_{K⁺})`, both lattice theta functions
agree (`main.tex:733`). -/
theorem cyclotomicMultiThetaLattice_lift_maxReal {p n : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (C : TauCeti.LinearCode (ZMod p) (Fin n))
    (zReal : (NumberField.maximalRealSubfield (CyclotomicField p ℚ) →+* ℂ) → ℍ) :
    let z : (CyclotomicField p ℚ →+* ℂ) → ℍ :=
      fun σ ↦ zReal (σ.comp (algebraMap (NumberField.maximalRealSubfield (CyclotomicField p ℚ))
        (CyclotomicField p ℚ)))
    cyclotomicMultiThetaLattice hp2 C z =
      ∑' x : cyclotomicCodeLattice p C,
        Complex.exp (2 * Real.pi * Complex.I *
          cyclotomicRealTwistedTrace hp2 zReal (cyclotomicNormForm hp2 x.1)) := by
  dsimp only
  rw [cyclotomicMultiThetaLattice_def]
  refine tsum_congr fun x ↦ ?_
  congr 1
  have hsum := sum_embeddings_over_maxReal hp2
    (fun σ ↦ (zReal (σ.comp (algebraMap (NumberField.maximalRealSubfield (CyclotomicField p ℚ))
      (CyclotomicField p ℚ))) : ℂ))
    (fun σ ↦ by
      have hr := NumberField.IsTotallyReal.complexEmbedding_isReal
        (σ.comp (algebraMap (NumberField.maximalRealSubfield (CyclotomicField p ℚ))
          (CyclotomicField p ℚ)))
      have heq : (NumberField.ComplexEmbedding.conjugate σ).comp
          (algebraMap (NumberField.maximalRealSubfield (CyclotomicField p ℚ))
            (CyclotomicField p ℚ)) =
          σ.comp (algebraMap (NumberField.maximalRealSubfield (CyclotomicField p ℚ))
            (CyclotomicField p ℚ)) := by
        ext a
        exact RingHom.congr_fun hr a
      rw [heq])
    (cyclotomicNormForm hp2 x.1) (fun τ ↦ (zReal τ : ℂ)) (fun _ ↦ rfl)
  change Real.pi * Complex.I *
      ∑ σ : CyclotomicField p ℚ →+* ℂ,
        (zReal (σ.comp (algebraMap (NumberField.maximalRealSubfield (CyclotomicField p ℚ))
          (CyclotomicField p ℚ))) : ℂ) *
          σ (cyclotomicNormForm hp2 x.1 : CyclotomicField p ℚ) = _
  rw [hsum]
  dsimp [cyclotomicRealTwistedTrace]
  ring

end CyclotomicMultiTheta

end Papers.arxiv_2504_12604
