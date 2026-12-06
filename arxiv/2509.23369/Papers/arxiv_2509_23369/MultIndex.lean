module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Derek Courchesne, Sébastien Tremblay,
   "Binary Representation in Multicomplex and Clifford Algebras", arXiv:2509.23369 (v1),
   https://arxiv.org/abs/2509.23369. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Star.StarAlgHom
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# Multiplier and Index Functions and Base-2 Binary Representation

Formalization of Section 2 (excluding concrete algebra examples) of Derek Courchesne and
Sébastien Tremblay, *Binary Representation in Multicomplex and Clifford Algebras*,
`arXiv:2509.23369v1` (`main.tex:75-129`).

## Main declarations

- `HasMultIndex`: predicate stating that a basis `b : Module.Basis ι K V` has multiplier
  function `s : ι → ι → K` and index function `r : ι → ι → ι`, i.e.,
  `b p * b q = s p q • b (r p q)`.
- `nonUnitalAlgHomOfSameMultIndex`, `ringEquivOfSameMultIndex`, `algEquivOfSameMultIndex`:
  homomorphism and algebra isomorphism between two spaces whose bases share the same multiplier
  and index functions.
- `bin` / `val` / `binEquiv`: fixed-width `k`-bit binary representation equivalence
  `Fin (2 ^ k) ≃ (Fin k → Fin 2)`.
- `bitXor`, `bitAnd`, `bitInner`: componentwise XOR, AND, and bit scalar product on
  `Fin (2 ^ k)`, together with their algebraic identities and high-bit block decompositions.

## Source correspondence

- `main.tex:94-96`: `HasMultIndex`,
  `hasMultIndex_iff`.
- `main.tex:88-90`: `HasMultIndex.mul_eq_sum`.
- `main.tex:101-103` (Remark 1): `nonUnitalAlgHomOfSameMultIndex`, `ringEquivOfSameMultIndex`,
  `algEquivOfSameMultIndex`.
- `main.tex:109-119`: `bin`, `bin_def`.
- `main.tex:121-129`: `val`, `val_def`, `val_bin`, `bin_val`, `binEquiv`.
- `main.tex:634-636`, `main.tex:713-719`: `bitInner` and its high-bit block identities.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_23369

section MultIndex

variable {ι K V : Type*} [CommRing K] [NonUnitalNonAssocRing V] [Module K V]

/-- A basis `b` of a `K`-algebra `V` admits multiplier function `s : ι → ι → K` and index
function `r : ι → ι → ι` if every product `b p * b q` lies on the axis `K • b (r p q)` with
scalar coefficient `s p q`. -/
@[expose] def HasMultIndex (b : Module.Basis ι K V) (s : ι → ι → K) (r : ι → ι → ι) : Prop :=
  ∀ p q : ι, b p * b q = s p q • b (r p q)

@[simp]
theorem hasMultIndex_iff {b : Module.Basis ι K V} {s : ι → ι → K} {r : ι → ι → ι} :
    HasMultIndex b s r ↔ ∀ p q : ι, b p * b q = s p q • b (r p q) :=
  Iff.rfl

theorem HasMultIndex.mul_basis {b : Module.Basis ι K V} {s : ι → ι → K} {r : ι → ι → ι}
    (h : HasMultIndex b s r) (p q : ι) :
    b p * b q = s p q • b (r p q) :=
  h p q

/-- Bilinear expansion of a product in terms of the multiplier and index functions. -/
theorem HasMultIndex.mul_eq_sum [Fintype ι] [IsScalarTower K V V] [SMulCommClass K V V]
    {b : Module.Basis ι K V} {s : ι → ι → K} {r : ι → ι → ι}
    (h : HasMultIndex b s r) (u v : V) :
    u * v = ∑ p : ι, ∑ q : ι, (b.repr u p * b.repr v q * s p q) • b (r p q) := by
  conv_lhs =>
    rw [← b.sum_repr u, ← b.sum_repr v, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [smul_mul_assoc, mul_smul_comm, h p q, smul_smul, smul_smul, mul_assoc]

/-- Uniqueness of the multiplier and index functions when the multiplier is nonzero. -/
theorem HasMultIndex.unique {b : Module.Basis ι K V} {s₁ s₂ : ι → ι → K} {r₁ r₂ : ι → ι → ι}
    (h₁ : HasMultIndex b s₁ r₁) (h₂ : HasMultIndex b s₂ r₂) {p q : ι} (hs : s₁ p q ≠ 0) :
    s₁ p q = s₂ p q ∧ r₁ p q = r₂ p q := by
  have heq : s₁ p q • b (r₁ p q) = s₂ p q • b (r₂ p q) := by
    rw [← h₁ p q, ← h₂ p q]
  have hrepr := congr_arg (fun x ↦ b.repr x (r₁ p q)) heq
  simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, Module.Basis.repr_self,
    Finsupp.single_eq_same, smul_eq_mul, mul_one] at hrepr
  by_cases hr : r₂ p q = r₁ p q
  · rw [hr, Finsupp.single_eq_same, mul_one] at hrepr
    exact ⟨hrepr, hr.symm⟩
  · rw [Finsupp.single_eq_of_ne (Ne.symm hr), mul_zero] at hrepr
    exact False.elim (hs hrepr)

end MultIndex

section MultIndexEquiv

variable {ι K : Type*} [CommRing K]

/-- If two bases of `K`-algebras share the exact same multiplier and index functions `(s, r)`,
the canonical basis equivalence is a non-unital `K`-algebra homomorphism. -/
@[expose] noncomputable def nonUnitalAlgHomOfSameMultIndex
    {V₁ V₂ : Type*} [NonUnitalNonAssocRing V₁] [Module K V₁]
    [IsScalarTower K V₁ V₁] [SMulCommClass K V₁ V₁]
    [NonUnitalNonAssocRing V₂] [Module K V₂]
    [IsScalarTower K V₂ V₂] [SMulCommClass K V₂ V₂]
    (b₁ : Module.Basis ι K V₁) (b₂ : Module.Basis ι K V₂)
    {s : ι → ι → K} {r : ι → ι → ι}
    (h₁ : HasMultIndex b₁ s r) (h₂ : HasMultIndex b₂ s r) :
    V₁ →ₙₐ[K] V₂ where
  toFun := b₁.equiv b₂ (Equiv.refl ι)
  map_zero' := (b₁.equiv b₂ (Equiv.refl ι)).map_zero
  map_add' x y := (b₁.equiv b₂ (Equiv.refl ι)).map_add x y
  map_smul' c x := (b₁.equiv b₂ (Equiv.refl ι)).map_smul c x
  map_mul' x y := by
    let e := b₁.equiv b₂ (Equiv.refl ι)
    change e (x * y) = e x * e y
    rw [← b₁.linearCombination_repr x, ← b₁.linearCombination_repr y]
    refine Finsupp.induction (b₁.repr x) (by simp) (fun p c fx _ _ hfx ↦ ?_)
    rw [map_add, Finsupp.linearCombination_single, add_mul, map_add e, map_add e, add_mul, hfx]
    congr 1
    refine Finsupp.induction (b₁.repr y) (by simp) (fun q d fy _ _ hfy ↦ ?_)
    rw [map_add, Finsupp.linearCombination_single, mul_add, map_add e, map_add e, mul_add, hfy]
    congr 1
    simp only [smul_mul_assoc, mul_smul_comm, map_smul, e, Module.Basis.equiv_apply,
      Equiv.refl_apply, h₁ p q, h₂ p q]

@[simp]
theorem nonUnitalAlgHomOfSameMultIndex_apply_basis
    {V₁ V₂ : Type*} [NonUnitalNonAssocRing V₁] [Module K V₁]
    [IsScalarTower K V₁ V₁] [SMulCommClass K V₁ V₁]
    [NonUnitalNonAssocRing V₂] [Module K V₂]
    [IsScalarTower K V₂ V₂] [SMulCommClass K V₂ V₂]
    (b₁ : Module.Basis ι K V₁) (b₂ : Module.Basis ι K V₂)
    {s : ι → ι → K} {r : ι → ι → ι}
    (h₁ : HasMultIndex b₁ s r) (h₂ : HasMultIndex b₂ s r) (p : ι) :
    nonUnitalAlgHomOfSameMultIndex b₁ b₂ h₁ h₂ (b₁ p) = b₂ p := by
  change (b₁.equiv b₂ (Equiv.refl ι)) (b₁ p) = b₂ p
  simp

/-- If two bases of non-unital (not necessarily associative) `K`-algebras share the same
multiplier and index functions `(s, r)`, the canonical `K`-linear basis equivalence `b₁.equiv b₂`
is a ring isomorphism (`V₁ ≃+* V₂`) commuting with `K`-scalar multiplication. -/
noncomputable def ringEquivOfSameMultIndex
    {V₁ V₂ : Type*} [NonUnitalNonAssocRing V₁] [Module K V₁]
    [IsScalarTower K V₁ V₁] [SMulCommClass K V₁ V₁]
    [NonUnitalNonAssocRing V₂] [Module K V₂]
    [IsScalarTower K V₂ V₂] [SMulCommClass K V₂ V₂]
    (b₁ : Module.Basis ι K V₁) (b₂ : Module.Basis ι K V₂)
    {s : ι → ι → K} {r : ι → ι → ι}
    (h₁ : HasMultIndex b₁ s r) (h₂ : HasMultIndex b₂ s r) :
    V₁ ≃+* V₂ :=
  let φ := nonUnitalAlgHomOfSameMultIndex b₁ b₂ h₁ h₂
  { toFun := b₁.equiv b₂ (Equiv.refl ι)
    invFun := (b₁.equiv b₂ (Equiv.refl ι)).symm
    left_inv := (b₁.equiv b₂ (Equiv.refl ι)).left_inv
    right_inv := (b₁.equiv b₂ (Equiv.refl ι)).right_inv
    map_add' := fun x y ↦ φ.map_add x y
    map_mul' := fun x y ↦ φ.map_mul x y }

@[simp]
theorem ringEquivOfSameMultIndex_apply_basis
    {V₁ V₂ : Type*} [NonUnitalNonAssocRing V₁] [Module K V₁]
    [IsScalarTower K V₁ V₁] [SMulCommClass K V₁ V₁]
    [NonUnitalNonAssocRing V₂] [Module K V₂]
    [IsScalarTower K V₂ V₂] [SMulCommClass K V₂ V₂]
    (b₁ : Module.Basis ι K V₁) (b₂ : Module.Basis ι K V₂)
    {s : ι → ι → K} {r : ι → ι → ι}
    (h₁ : HasMultIndex b₁ s r) (h₂ : HasMultIndex b₂ s r) (p : ι) :
    ringEquivOfSameMultIndex b₁ b₂ h₁ h₂ (b₁ p) = b₂ p :=
  nonUnitalAlgHomOfSameMultIndex_apply_basis b₁ b₂ h₁ h₂ p

@[simp]
theorem ringEquivOfSameMultIndex_map_smul
    {V₁ V₂ : Type*} [NonUnitalNonAssocRing V₁] [Module K V₁]
    [IsScalarTower K V₁ V₁] [SMulCommClass K V₁ V₁]
    [NonUnitalNonAssocRing V₂] [Module K V₂]
    [IsScalarTower K V₂ V₂] [SMulCommClass K V₂ V₂]
    (b₁ : Module.Basis ι K V₁) (b₂ : Module.Basis ι K V₂)
    {s : ι → ι → K} {r : ι → ι → ι}
    (h₁ : HasMultIndex b₁ s r) (h₂ : HasMultIndex b₂ s r) (c : K) (x : V₁) :
    ringEquivOfSameMultIndex b₁ b₂ h₁ h₂ (c • x) =
      c • ringEquivOfSameMultIndex b₁ b₂ h₁ h₂ x :=
  (b₁.equiv b₂ (Equiv.refl ι)).map_smul c x

/-- If two bases of unital `K`-algebras share the same multiplier and index functions `(s, r)` and
map a common index `e₀` to `1`, the canonical basis equivalence is a unital `K`-algebra
isomorphism. -/
noncomputable def algEquivOfSameMultIndex
    {A₁ A₂ : Type*} [Ring A₁] [Algebra K A₁] [Ring A₂] [Algebra K A₂]
    (b₁ : Module.Basis ι K A₁) (b₂ : Module.Basis ι K A₂)
    {s : ι → ι → K} {r : ι → ι → ι}
    (h₁ : HasMultIndex b₁ s r) (h₂ : HasMultIndex b₂ s r)
    (e₀ : ι) (hb₁ : b₁ e₀ = 1) (hb₂ : b₂ e₀ = 1) :
    A₁ ≃ₐ[K] A₂ :=
  let φ := nonUnitalAlgHomOfSameMultIndex b₁ b₂ h₁ h₂
  have h1 : φ 1 = 1 := by
    have h0 : φ (b₁ e₀) = b₂ e₀ := nonUnitalAlgHomOfSameMultIndex_apply_basis b₁ b₂ h₁ h₂ e₀
    simpa [hb₁, hb₂] using h0
  { toFun := b₁.equiv b₂ (Equiv.refl ι)
    invFun := (b₁.equiv b₂ (Equiv.refl ι)).symm
    left_inv := (b₁.equiv b₂ (Equiv.refl ι)).left_inv
    right_inv := (b₁.equiv b₂ (Equiv.refl ι)).right_inv
    map_add' := fun x y ↦ φ.map_add x y
    map_mul' := fun x y ↦ φ.map_mul x y
    commutes' := fun c ↦ by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      change φ (c • 1) = c • 1
      rw [map_smul, h1] }

@[simp]
theorem algEquivOfSameMultIndex_apply_basis
    {A₁ A₂ : Type*} [Ring A₁] [Algebra K A₁] [Ring A₂] [Algebra K A₂]
    (b₁ : Module.Basis ι K A₁) (b₂ : Module.Basis ι K A₂)
    {s : ι → ι → K} {r : ι → ι → ι}
    (h₁ : HasMultIndex b₁ s r) (h₂ : HasMultIndex b₂ s r)
    (e₀ : ι) (hb₁ : b₁ e₀ = 1) (hb₂ : b₂ e₀ = 1) (p : ι) :
    algEquivOfSameMultIndex b₁ b₂ h₁ h₂ e₀ hb₁ hb₂ (b₁ p) = b₂ p :=
  nonUnitalAlgHomOfSameMultIndex_apply_basis b₁ b₂ h₁ h₂ p

end MultIndexEquiv

section BinaryRepresentation

/-- Fixed-length `k`-bit binary representation of `n : Fin (2 ^ k)`, where bit `j` is the
coefficient of `2 ^ j` (`0` is least significant, `k - 1` is most significant). -/
@[expose] def bin (k : ℕ) (n : Fin (2 ^ k)) : Fin k → Fin 2 :=
  fun j ↦ ⟨(n.1 / 2 ^ j.1) % 2, Nat.mod_lt _ (by omega)⟩

theorem bin_def (k : ℕ) (n : Fin (2 ^ k)) :
    bin k n = fun j ↦ ⟨(n.1 / 2 ^ j.1) % 2, Nat.mod_lt _ (by omega)⟩ :=
  rfl

@[simp]
theorem bin_apply (k : ℕ) (n : Fin (2 ^ k)) (j : Fin k) :
    (bin k n j).1 = (n.1 / 2 ^ j.1) % 2 :=
  rfl

/-- Upper bound `∑ j : Fin k, (b j).1 * 2 ^ j.1 < 2 ^ k` for binary evaluation. -/
theorem val_sum_lt : ∀ (k : ℕ) (b : Fin k → Fin 2),
    ∑ j : Fin k, (b j).1 * 2 ^ j.1 < 2 ^ k
  | 0, _ => by simp
  | k + 1, b => by
    rw [Fin.sum_univ_succ, pow_succ']
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
    have hb0 : (b 0).1 < 2 := (b 0).2
    have ih := val_sum_lt k (fun j ↦ b j.succ)
    have hsum : (∑ x : Fin k, (b x.succ).1 * (2 * 2 ^ x.1)) =
        2 * ∑ x : Fin k, (b x.succ).1 * 2 ^ x.1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hsum]
    omega

/-- Inverse of the base-2 numeral representation function, sending a `k`-tuple of bits to the
natural number `∑ j, b_j * 2 ^ j < 2 ^ k`. -/
@[expose] def val (k : ℕ) (b : Fin k → Fin 2) : Fin (2 ^ k) :=
  ⟨∑ j : Fin k, (b j).1 * 2 ^ j.1, val_sum_lt k b⟩

theorem val_def (k : ℕ) (b : Fin k → Fin 2) :
    val k b = ⟨∑ j : Fin k, (b j).1 * 2 ^ j.1, val_sum_lt k b⟩ :=
  rfl

@[simp]
theorem val_apply (k : ℕ) (b : Fin k → Fin 2) :
    (val k b).1 = ∑ j : Fin k, (b j).1 * 2 ^ j.1 :=
  rfl

/-- `val k` is a left inverse to `bin k`. -/
@[simp]
theorem val_bin : ∀ (k : ℕ) (n : Fin (2 ^ k)), val k (bin k n) = n
  | 0, n => by
    ext
    have hn : n.1 < 1 := by simp
    simp
  | k + 1, n => by
    ext
    rw [val_apply, Fin.sum_univ_succ]
    simp only [bin_apply, Fin.val_zero, pow_zero, Nat.div_one, mul_one, Fin.val_succ, pow_succ']
    have hdiv : n.1 / 2 < 2 ^ k := by
      have hn : n.1 < 2 * 2 ^ k := by simpa [pow_succ'] using n.2
      omega
    have ih : ∑ j : Fin k, ((n.1 / 2) / 2 ^ j.1) % 2 * 2 ^ j.1 = n.1 / 2 := by
      simpa [val_apply, bin_apply] using congr_arg Fin.val (val_bin k ⟨n.1 / 2, hdiv⟩)
    have hsum : (∑ x : Fin k, (n.1 / (2 * 2 ^ x.1)) % 2 * (2 * 2 ^ x.1)) =
        2 * ∑ x : Fin k, ((n.1 / 2) / 2 ^ x.1) % 2 * 2 ^ x.1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Nat.div_div_eq_div_mul]
      ring
    rw [hsum, ih]
    omega

/-- `bin k` is a left inverse to `val k`. -/
@[simp]
theorem bin_val : ∀ (k : ℕ) (b : Fin k → Fin 2), bin k (val k b) = b
  | 0, b => by
    ext j
    exact Fin.elim0 j
  | k + 1, b => by
    ext j
    refine Fin.cases ?_ ?_ j
    · simp only [bin_apply, val_apply, Fin.sum_univ_succ, Fin.val_zero, pow_zero, Nat.div_one,
        mul_one, Fin.val_succ, pow_succ']
      have hb0 : (b 0).1 < 2 := (b 0).2
      have hsum : (∑ x : Fin k, (b x.succ).1 * (2 * 2 ^ x.1)) =
          2 * ∑ x : Fin k, (b x.succ).1 * 2 ^ x.1 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hsum]
      omega
    · intro i
      have ih := congr_arg (fun f ↦ (f i).1) (bin_val k (fun x ↦ b x.succ))
      simp only [bin_apply, val_apply, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one,
        Fin.val_succ, pow_succ'] at ih ⊢
      have hb0 : (b 0).1 < 2 := (b 0).2
      have hsum : (∑ x : Fin k, (b x.succ).1 * (2 * 2 ^ x.1)) =
          2 * ∑ x : Fin k, (b x.succ).1 * 2 ^ x.1 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hsum, ← Nat.div_div_eq_div_mul]
      have hdiv2 : ((b 0).1 + 2 * ∑ x : Fin k, (b x.succ).1 * 2 ^ x.1) / 2 =
          ∑ x : Fin k, (b x.succ).1 * 2 ^ x.1 := by
        omega
      rw [hdiv2]
      exact ih

/-- Equivalence between `Fin (2 ^ k)` and `k`-bit binary tuples `Fin k → Fin 2`. -/
@[expose] def binEquiv (k : ℕ) : Fin (2 ^ k) ≃ (Fin k → Fin 2) where
  toFun := bin k
  invFun := val k
  left_inv := val_bin k
  right_inv := bin_val k

@[simp]
theorem binEquiv_apply (k : ℕ) (n : Fin (2 ^ k)) : binEquiv k n = bin k n :=
  rfl

@[simp]
theorem binEquiv_symm_apply (k : ℕ) (b : Fin k → Fin 2) : (binEquiv k).symm b = val k b :=
  rfl

@[simp]
theorem bin_zero (k : ℕ) : bin k 0 = 0 := by
  ext j
  simp [bin_apply]

@[simp]
theorem val_zero (k : ℕ) : val k 0 = 0 := by
  ext
  simp [val_apply]

/-- Componentwise (bitwise) XOR operation on `Fin (2 ^ k)`. -/
@[expose] def bitXor (k : ℕ) (p q : Fin (2 ^ k)) : Fin (2 ^ k) :=
  val k fun j ↦ bin k p j + bin k q j

theorem bitXor_def (k : ℕ) (p q : Fin (2 ^ k)) :
    bitXor k p q = val k fun j ↦ bin k p j + bin k q j :=
  rfl

@[simp]
theorem bin_bitXor (k : ℕ) (p q : Fin (2 ^ k)) (j : Fin k) :
    bin k (bitXor k p q) j = bin k p j + bin k q j := by
  simp [bitXor_def]

theorem bitXor_comm (k : ℕ) (p q : Fin (2 ^ k)) :
    bitXor k p q = bitXor k q p := by
  apply (binEquiv k).injective
  ext j
  simp [add_comm]

theorem bitXor_assoc (k : ℕ) (p q r : Fin (2 ^ k)) :
    bitXor k (bitXor k p q) r = bitXor k p (bitXor k q r) := by
  apply (binEquiv k).injective
  ext j
  simp [add_assoc]

@[simp]
theorem bitXor_zero (k : ℕ) (p : Fin (2 ^ k)) :
    bitXor k p 0 = p := by
  apply (binEquiv k).injective
  ext j
  simp only [binEquiv_apply, bin_bitXor, bin_zero, Pi.zero_apply, add_zero]

@[simp]
theorem zero_bitXor (k : ℕ) (p : Fin (2 ^ k)) :
    bitXor k 0 p = p := by
  rw [bitXor_comm, bitXor_zero]

@[simp]
theorem bitXor_self (k : ℕ) (p : Fin (2 ^ k)) :
    bitXor k p p = 0 := by
  apply (binEquiv k).injective
  ext j
  simp only [binEquiv_apply, bin_bitXor, bin_zero, Pi.zero_apply]
  change ((bin k p j).1 + (bin k p j).1) % 2 = 0
  omega

@[simp]
theorem bitXor_cancel_right (k : ℕ) (p q : Fin (2 ^ k)) :
    bitXor k (bitXor k p q) q = p := by
  rw [bitXor_assoc, bitXor_self, bitXor_zero]

@[simp]
theorem bitXor_cancel_left (k : ℕ) (p q : Fin (2 ^ k)) :
    bitXor k p (bitXor k p q) = q := by
  rw [← bitXor_assoc, bitXor_self, zero_bitXor]

/-- Componentwise (bitwise) AND operation on `Fin (2 ^ k)`. -/
@[expose] def bitAnd (k : ℕ) (p q : Fin (2 ^ k)) : Fin (2 ^ k) :=
  val k fun j ↦ bin k p j * bin k q j

theorem bitAnd_def (k : ℕ) (p q : Fin (2 ^ k)) :
    bitAnd k p q = val k fun j ↦ bin k p j * bin k q j :=
  rfl

@[simp]
theorem bin_bitAnd (k : ℕ) (p q : Fin (2 ^ k)) (j : Fin k) :
    bin k (bitAnd k p q) j = bin k p j * bin k q j := by
  simp [bitAnd_def]

theorem bitAnd_comm (k : ℕ) (p q : Fin (2 ^ k)) :
    bitAnd k p q = bitAnd k q p := by
  apply (binEquiv k).injective
  ext j
  simp [mul_comm]

@[simp]
theorem bitAnd_zero (k : ℕ) (p : Fin (2 ^ k)) :
    bitAnd k p 0 = 0 := by
  apply (binEquiv k).injective
  ext j
  simp only [binEquiv_apply, bin_bitAnd, bin_zero, Pi.zero_apply, mul_zero]

@[simp]
theorem zero_bitAnd (k : ℕ) (p : Fin (2 ^ k)) :
    bitAnd k 0 p = 0 := by
  rw [bitAnd_comm, bitAnd_zero]

/-- Binary inner product `⟨p, q⟩ = ∑_{j=0}^{k-1} p_j ∧ q_j` on `Fin (2 ^ k)`. -/
@[expose] def bitInner (k : ℕ) (p q : Fin (2 ^ k)) : ℕ :=
  ∑ j : Fin k, (bin k p j).1 * (bin k q j).1

theorem bitInner_def (k : ℕ) (p q : Fin (2 ^ k)) :
    bitInner k p q = ∑ j : Fin k, (bin k p j).1 * (bin k q j).1 :=
  rfl

theorem bitInner_comm (k : ℕ) (p q : Fin (2 ^ k)) :
    bitInner k p q = bitInner k q p := by
  simp only [bitInner_def, mul_comm]

@[simp]
theorem bitInner_zero (k : ℕ) (p : Fin (2 ^ k)) :
    bitInner k p 0 = 0 := by
  simp [bitInner_def]

@[simp]
theorem zero_bitInner (k : ℕ) (p : Fin (2 ^ k)) :
    bitInner k 0 p = 0 := by
  rw [bitInner_comm, bitInner_zero]

/-- Embedding `Fin (2 ^ n)` into the lower half of `Fin (2 ^ (n + 1))`. -/
@[expose] def lowHalf (n : ℕ) (p : Fin (2 ^ n)) : Fin (2 ^ (n + 1)) :=
  ⟨p.1, lt_of_lt_of_le p.2 (Nat.pow_le_pow_right (by omega) (Nat.le_succ n))⟩

/-- Embedding `Fin (2 ^ n)` into the upper half `p + 2 ^ n` of `Fin (2 ^ (n + 1))`. -/
@[expose] def highHalf (n : ℕ) (p : Fin (2 ^ n)) : Fin (2 ^ (n + 1)) :=
  ⟨p.1 + 2 ^ n, by
    rw [pow_succ']
    have := p.2
    omega⟩

@[simp]
theorem lowHalf_val (n : ℕ) (p : Fin (2 ^ n)) : (lowHalf n p).1 = p.1 :=
  rfl

@[simp]
theorem highHalf_val (n : ℕ) (p : Fin (2 ^ n)) : (highHalf n p).1 = p.1 + 2 ^ n :=
  rfl

@[simp]
theorem bin_lowHalf_castSucc (n : ℕ) (p : Fin (2 ^ n)) (j : Fin n) :
    bin (n + 1) (lowHalf n p) j.castSucc = bin n p j := by
  ext
  simp [bin_apply, lowHalf]

@[simp]
theorem bin_lowHalf_last (n : ℕ) (p : Fin (2 ^ n)) :
    bin (n + 1) (lowHalf n p) (Fin.last n) = 0 := by
  ext
  simp only [bin_apply, lowHalf, Fin.val_last, Fin.val_zero]
  rw [Nat.div_eq_of_lt p.2]

@[simp]
theorem bin_highHalf_castSucc (n : ℕ) (p : Fin (2 ^ n)) (j : Fin n) :
    bin (n + 1) (highHalf n p) j.castSucc = bin n p j := by
  ext
  simp only [bin_apply, highHalf, Fin.val_castSucc]
  have hpow : 2 ^ n = 2 ^ j.1 * 2 ^ (n - j.1) := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt j.2)]
  have hge1 : 1 ≤ n - j.1 := by omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n - j.1 ≠ 0)
  have hpow2 : 2 ^ n = 2 ^ j.1 * (2 * 2 ^ m) := by
    rw [hpow, hm, pow_succ']
  have hdiv : (p.1 + 2 ^ n) / 2 ^ j.1 = p.1 / 2 ^ j.1 + 2 * 2 ^ m := by
    calc (p.1 + 2 ^ n) / 2 ^ j.1
        = (p.1 + 2 ^ j.1 * (2 * 2 ^ m)) / 2 ^ j.1 := by congr 2
      _ = p.1 / 2 ^ j.1 + 2 * 2 ^ m :=
          Nat.add_mul_div_left _ _ (Nat.two_pow_pos j.1)
  rw [hdiv]
  omega

@[simp]
theorem bin_highHalf_last (n : ℕ) (p : Fin (2 ^ n)) :
    bin (n + 1) (highHalf n p) (Fin.last n) = 1 := by
  ext
  simp only [bin_apply, highHalf, Fin.val_last, Fin.val_one]
  rw [Nat.add_div_right _ (Nat.two_pow_pos n), Nat.div_eq_of_lt p.2]

@[simp]
theorem bitInner_lowHalf_lowHalf (n : ℕ) (p q : Fin (2 ^ n)) :
    bitInner (n + 1) (lowHalf n p) (lowHalf n q) = bitInner n p q := by
  rw [bitInner_def, Fin.sum_univ_castSucc]
  simp [bitInner_def]

@[simp]
theorem bitInner_highHalf_lowHalf (n : ℕ) (p q : Fin (2 ^ n)) :
    bitInner (n + 1) (highHalf n p) (lowHalf n q) = bitInner n p q := by
  rw [bitInner_def, Fin.sum_univ_castSucc]
  simp [bitInner_def]

@[simp]
theorem bitInner_lowHalf_highHalf (n : ℕ) (p q : Fin (2 ^ n)) :
    bitInner (n + 1) (lowHalf n p) (highHalf n q) = bitInner n p q := by
  rw [bitInner_def, Fin.sum_univ_castSucc]
  simp [bitInner_def]

@[simp]
theorem bitInner_highHalf_highHalf (n : ℕ) (p q : Fin (2 ^ n)) :
    bitInner (n + 1) (highHalf n p) (highHalf n q) = bitInner n p q + 1 := by
  rw [bitInner_def, Fin.sum_univ_castSucc]
  simp [bitInner_def]

/-- Equivalence between `Fin (2 ^ k)` and the power set `Finset (Fin k)` sending `p` to the set of
bit positions `j` with `bin k p j = 1`. -/
noncomputable def finTwoPowEquivFinset (k : ℕ) : Fin (2 ^ k) ≃ Finset (Fin k) where
  toFun p := Finset.univ.filter fun j : Fin k ↦ bin k p j = 1
  invFun s := val k fun j : Fin k ↦ by classical exact if j ∈ s then 1 else 0
  left_inv p := by
    apply (binEquiv k).injective
    ext j
    simp only [binEquiv_apply, bin_val, Finset.mem_filter, Finset.mem_univ, true_and]
    generalize bin k p j = b
    fin_cases b <;> simp
  right_inv s := by
    ext j
    simp

@[simp]
theorem mem_finTwoPowEquivFinset (k : ℕ) (p : Fin (2 ^ k)) (j : Fin k) :
    j ∈ finTwoPowEquivFinset k p ↔ bin k p j = 1 := by
  simp [finTwoPowEquivFinset]

end BinaryRepresentation

end Papers.arxiv_2509_23369
