module

public import Mathlib.Data.Int.GCD
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferit Öztürk, "Curves on surfaces with
   prescribed pairwise intersection numbers", arXiv:2508.16323,
   https://arxiv.org/abs/2508.16323v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Combinatorial and Number-Theoretic Definitions for Intersection Schemes

Defines ordered `N`-schemes `NScheme N`, permutations `NScheme.perm`, the Plücker relations
`HasSquare` (`□`) and `HasBsquare` (`⊠`), the GCD triangle condition `HasTriangle` (`△`), the
2- and 3-adic conditions `HasCircledast2` (`⊛₂`) and `HasCircledast3` (`⊛₃`), the `toz`
invariant, `HasCircledast` (`⊛`), and the exact local `p`-adic realizability predicate
`PAdicRealizable`.
-/

public section

namespace Papers.arxiv_2508_16323

/-- An `N`-scheme encodes the ordered `N.choose 2`-tuple `(m_{ij})_{1 ≤ i < j ≤ N}` of prescribed
pairwise algebraic intersection integers via its canonical skew-symmetric extension
`Fin N → Fin N → ℤ`. -/
structure NScheme (N : ℕ) where
  /-- Underlying skew-symmetric integer entry function. -/
  toFun : Fin N → Fin N → ℤ
  /-- Skew-symmetry `m j i = - m i j`. -/
  skew' : ∀ i j : Fin N, toFun j i = -toFun i j

instance {N : ℕ} : FunLike (NScheme N) (Fin N) (Fin N → ℤ) where
  coe m := m.toFun
  coe_injective m₁ m₂ h := by
    cases m₁
    cases m₂
    simp only [NScheme.mk.injEq]
    exact h

namespace NScheme

@[simp]
theorem coe_mk {N : ℕ} (f : Fin N → Fin N → ℤ) (hf : ∀ i j, f j i = -f i j) :
    ((⟨f, hf⟩ : NScheme N) : Fin N → Fin N → ℤ) = f := by rfl

@[simp]
theorem diag {N : ℕ} (m : NScheme N) (i : Fin N) : m i i = 0 := by
  have h : m i i = -m i i := m.skew' i i
  omega

theorem skew {N : ℕ} (m : NScheme N) (i j : Fin N) : m j i = -m i j :=
  m.skew' i j

@[ext]
theorem ext_lt {N : ℕ} {m₁ m₂ : NScheme N}
    (h : ∀ {i j : Fin N}, i < j → m₁ i j = m₂ i j) : m₁ = m₂ := by
  apply DFunLike.ext
  intro i
  funext j
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact h hij
  · simp
  · rw [m₁.skew j i, m₂.skew j i, h hij]

/-- Construct an `NScheme N` from upper-triangular entries `(i < j)`. -/
def ofUpper {N : ℕ} (f : ∀ i j : Fin N, i < j → ℤ) : NScheme N where
  toFun i j :=
    if h1 : i < j then f i j h1
    else if h2 : j < i then -f j i h2
    else 0
  skew' i j := by
    rcases lt_trichotomy i j with hij | rfl | hij
    · simp [hij, not_lt_of_gt hij]
    · simp
    · simp [hij, not_lt_of_gt hij]

@[simp]
theorem ofUpper_apply_lt {N : ℕ} (f : ∀ i j : Fin N, i < j → ℤ) {i j : Fin N} (hij : i < j) :
    ofUpper f i j = f i j hij := by
  simp [ofUpper, hij]

/-- Construct a `2`-scheme `(m12)`. -/
def scheme2 (m12 : ℤ) : NScheme 2 :=
  ofUpper fun i j _ ↦ if i.val = 0 ∧ j.val = 1 then m12 else 0

@[simp]
theorem scheme2_01 (m12 : ℤ) : scheme2 m12 0 1 = m12 := by
  simp [scheme2]

/-- Construct a `3`-scheme `(m12; m13, m23)`. -/
def scheme3 (m12 m13 m23 : ℤ) : NScheme 3 :=
  ofUpper fun i j _ ↦
    if i.val = 0 ∧ j.val = 1 then m12
    else if i.val = 0 ∧ j.val = 2 then m13
    else m23

@[simp]
theorem scheme3_01 (m12 m13 m23 : ℤ) : scheme3 m12 m13 m23 0 1 = m12 := by
  simp [scheme3]

@[simp]
theorem scheme3_02 (m12 m13 m23 : ℤ) : scheme3 m12 m13 m23 0 2 = m13 := by
  simp [scheme3]

@[simp]
theorem scheme3_12 (m12 m13 m23 : ℤ) : scheme3 m12 m13 m23 1 2 = m23 := by
  simp [scheme3]

/-- Construct a `4`-scheme `(m12; m13, m23; m14, m24, m34)`. -/
def scheme4 (m12 m13 m23 m14 m24 m34 : ℤ) : NScheme 4 :=
  ofUpper fun i j _ ↦
    if i.val = 0 ∧ j.val = 1 then m12
    else if i.val = 0 ∧ j.val = 2 then m13
    else if i.val = 1 ∧ j.val = 2 then m23
    else if i.val = 0 ∧ j.val = 3 then m14
    else if i.val = 1 ∧ j.val = 3 then m24
    else m34

@[simp]
theorem scheme4_01 (a b c d e f : ℤ) : scheme4 a b c d e f 0 1 = a := by simp [scheme4]
@[simp]
theorem scheme4_02 (a b c d e f : ℤ) : scheme4 a b c d e f 0 2 = b := by simp [scheme4]
@[simp]
theorem scheme4_12 (a b c d e f : ℤ) : scheme4 a b c d e f 1 2 = c := by simp [scheme4]
@[simp]
theorem scheme4_03 (a b c d e f : ℤ) : scheme4 a b c d e f 0 3 = d := by simp [scheme4]
@[simp]
theorem scheme4_13 (a b c d e f : ℤ) : scheme4 a b c d e f 1 3 = e := by simp [scheme4]
@[simp]
theorem scheme4_23 (a b c d e f : ℤ) : scheme4 a b c d e f 2 3 = f := by simp [scheme4]

instance {N : ℕ} : Zero (NScheme N) where
  zero := ⟨fun _ _ ↦ 0, fun _ _ ↦ by simp⟩

instance {N : ℕ} : Neg (NScheme N) where
  neg m := ⟨fun i j ↦ -m i j, fun i j ↦ by rw [m.skew i j]⟩

instance {N : ℕ} : Add (NScheme N) where
  add m₁ m₂ := ⟨fun i j ↦ m₁ i j + m₂ i j, fun i j ↦ by rw [m₁.skew i j, m₂.skew i j]; ring⟩

instance {N : ℕ} : Sub (NScheme N) where
  sub m₁ m₂ := ⟨fun i j ↦ m₁ i j - m₂ i j, fun i j ↦ by rw [m₁.skew i j, m₂.skew i j]; ring⟩

instance {N : ℕ} : SMul ℤ (NScheme N) where
  smul c m := ⟨fun i j ↦ c * m i j, fun i j ↦ by rw [m.skew i j]; ring⟩

instance {N : ℕ} : SMul ℕ (NScheme N) where
  smul n m := (n : ℤ) • m

@[simp] theorem zero_apply {N : ℕ} (i j : Fin N) : (0 : NScheme N) i j = 0 := by rfl
@[simp] theorem neg_apply {N : ℕ} (m : NScheme N) (i j : Fin N) : (-m) i j = -m i j := by rfl
@[simp] theorem add_apply {N : ℕ} (m₁ m₂ : NScheme N) (i j : Fin N) :
    (m₁ + m₂) i j = m₁ i j + m₂ i j := by rfl
@[simp] theorem sub_apply {N : ℕ} (m₁ m₂ : NScheme N) (i j : Fin N) :
    (m₁ - m₂) i j = m₁ i j - m₂ i j := by rfl
@[simp] theorem zsmul_apply {N : ℕ} (c : ℤ) (m : NScheme N) (i j : Fin N) :
    (c • m) i j = c * m i j := by rfl
@[simp] theorem nsmul_apply {N : ℕ} (n : ℕ) (m : NScheme N) (i j : Fin N) :
    (n • m) i j = (n : ℤ) * m i j := by rfl

instance {N : ℕ} : AddCommGroup (NScheme N) where
  add_assoc a b c := by ext i j hij; simp [add_assoc]
  zero_add a := by ext i j hij; simp
  add_zero a := by ext i j hij; simp
  nsmul n m := n • m
  nsmul_zero m := by ext i j hij; simp
  nsmul_succ n m := by ext i j hij; simp; ring
  zsmul c m := c • m
  zsmul_zero' m := by ext i j hij; simp
  zsmul_succ' n m := by ext i j hij; simp; ring
  zsmul_neg' n m := by ext i j hij; simp [Int.negSucc_eq]; ring
  neg_add_cancel a := by ext i j hij; simp
  sub_eq_add_neg a b := by ext i j hij; simp [sub_eq_add_neg]
  add_comm a b := by ext i j hij; simp [add_comm]

instance {N : ℕ} : Module ℤ (NScheme N) where
  one_smul a := by ext i j hij; simp
  mul_smul c₁ c₂ a := by ext i j hij; simp [mul_assoc]
  smul_zero c := by ext i j hij; simp
  smul_add c a b := by ext i j hij; simp
  add_smul c₁ c₂ a := by ext i j hij; simp [add_mul]
  zero_smul a := by ext i j hij; simp

/-- All upper-triangular entries `m_{ij}` (`i < j`) are nonzero. -/
def AllNonzero {N : ℕ} (m : NScheme N) : Prop :=
  ∀ ⦃i j : Fin N⦄, i < j → m i j ≠ 0

theorem allNonzero_ne {N : ℕ} {m : NScheme N} (hm : m.AllNonzero) {i j : Fin N}
    (hij : i ≠ j) : m i j ≠ 0 := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact hm h
  · rw [m.skew j i]; exact neg_ne_zero.mpr (hm h)

/-- Permute indices of an `N`-scheme by `σ : Equiv.Perm (Fin N)`, corresponding to `m^σ`. -/
def perm {N : ℕ} (σ : Equiv.Perm (Fin N)) (m : NScheme N) : NScheme N where
  toFun i j := m (σ i) (σ j)
  skew' i j := m.skew (σ i) (σ j)

@[simp]
theorem perm_apply {N : ℕ} (σ : Equiv.Perm (Fin N)) (m : NScheme N) (i j : Fin N) :
    m.perm σ i j = m (σ i) (σ j) := by rfl

theorem perm_apply_lt {N : ℕ} (σ : Equiv.Perm (Fin N)) (m : NScheme N) {i j : Fin N}
    (_h : σ i < σ j) : m.perm σ i j = m (σ i) (σ j) := by rfl

theorem perm_apply_gt {N : ℕ} (σ : Equiv.Perm (Fin N)) (m : NScheme N) {i j : Fin N}
    (_h : σ j < σ i) : m.perm σ i j = -m (σ j) (σ i) := by
  rw [perm_apply, m.skew (σ j) (σ i)]

@[simp]
theorem perm_one {N : ℕ} (m : NScheme N) : m.perm 1 = m := by
  ext i j hij; simp

theorem perm_mul {N : ℕ} (σ τ : Equiv.Perm (Fin N)) (m : NScheme N) :
    m.perm (σ * τ) = (m.perm σ).perm τ := by
  ext i j hij; simp

theorem AllNonzero.perm {N : ℕ} {m : NScheme N} (hm : m.AllNonzero)
    (σ : Equiv.Perm (Fin N)) : (m.perm σ).AllNonzero := by
  intro i j hij
  exact allNonzero_ne hm (fun h ↦ hij.ne (σ.injective h))

end NScheme

/-- Condition `(△)` (`\ref{triangle}`): for every triple `i < j < k`, the three pairwise GCDs
`(m_{ij}, m_{ik})`, `(m_{ij}, m_{jk})`, `(m_{ik}, m_{jk})` coincide. -/
def HasTriangle {N : ℕ} (m : NScheme N) : Prop :=
  ∀ i j k : Fin N, i < j → j < k →
    Int.gcd (m i j) (m i k) = Int.gcd (m i j) (m j k) ∧
      Int.gcd (m i j) (m j k) = Int.gcd (m i k) (m j k)

private lemma triPred_swap_12 {N : ℕ} (m : NScheme N) {i j k : Fin N}
    (h : Int.gcd (m i j) (m i k) = Int.gcd (m i j) (m j k) ∧
      Int.gcd (m i j) (m j k) = Int.gcd (m i k) (m j k)) :
    Int.gcd (m j i) (m j k) = Int.gcd (m j i) (m i k) ∧
      Int.gcd (m j i) (m i k) = Int.gcd (m j k) (m i k) := by
  rw [m.skew i j, Int.neg_gcd, Int.neg_gcd]
  exact ⟨h.1.symm, h.1.trans (h.2.trans (Int.gcd_comm _ _))⟩

private lemma triPred_swap_23 {N : ℕ} (m : NScheme N) {i j k : Fin N}
    (h : Int.gcd (m i j) (m i k) = Int.gcd (m i j) (m j k) ∧
      Int.gcd (m i j) (m j k) = Int.gcd (m i k) (m j k)) :
    Int.gcd (m i k) (m i j) = Int.gcd (m i k) (m k j) ∧
      Int.gcd (m i k) (m k j) = Int.gcd (m i j) (m k j) := by
  rw [m.skew j k, Int.gcd_neg, Int.gcd_neg, Int.gcd_comm (m i k) (m i j)]
  exact ⟨h.1.trans h.2, h.2.symm⟩

private lemma triPred_of_le {N : ℕ} (m : NScheme N) (hm : HasTriangle m) {a b c : Fin N}
    (hab : a ≤ b) (hbc : b ≤ c) :
    Int.gcd (m a b) (m a c) = Int.gcd (m a b) (m b c) ∧
      Int.gcd (m a b) (m b c) = Int.gcd (m a c) (m b c) := by
  rcases lt_or_eq_of_le hab with hab | rfl
  · rcases lt_or_eq_of_le hbc with hbc | rfl
    · exact hm a b c hab hbc
    · rw [NScheme.diag, Int.gcd_zero_right]; simp
  · simp

theorem hasTriangle_iff_all {N : ℕ} (m : NScheme N) :
    HasTriangle m ↔ ∀ i j k : Fin N,
      Int.gcd (m i j) (m i k) = Int.gcd (m i j) (m j k) ∧
        Int.gcd (m i j) (m j k) = Int.gcd (m i k) (m j k) := by
  constructor
  · intro hm i j k
    have step : ∀ a b c : Fin N, a ≤ b →
        Int.gcd (m a b) (m a c) = Int.gcd (m a b) (m b c) ∧
          Int.gcd (m a b) (m b c) = Int.gcd (m a c) (m b c) := by
      intro a b c hab
      rcases le_total b c with hbc | hcb
      · exact triPred_of_le m hm hab hbc
      · apply triPred_swap_23 m
        rcases le_total a c with hac | hca
        · exact triPred_of_le m hm hac hcb
        · exact triPred_swap_12 m (triPred_of_le m hm hca hab)
    rcases le_total i j with hij | hji
    · exact step i j k hij
    · exact triPred_swap_12 m (step j i k hji)
  · intro hm i j k _ _
    exact hm i j k

theorem HasTriangle.perm {N : ℕ} {m : NScheme N} (hm : HasTriangle m)
    (σ : Equiv.Perm (Fin N)) : HasTriangle (m.perm σ) := by
  rw [hasTriangle_iff_all] at hm ⊢
  intro i j k
  exact hm (σ i) (σ j) (σ k)

/-- Plücker expression `μ_{ijkl} = m_{ij} m_{kl} - m_{ik} m_{jl} + m_{il} m_{jk}`. -/
def pluckerQuad {N : ℕ} (m : NScheme N) (i j k l : Fin N) : ℤ :=
  m i j * m k l - m i k * m j l + m i l * m j k

theorem pluckerQuad_def {N : ℕ} (m : NScheme N) (i j k l : Fin N) :
    pluckerQuad m i j k l = m i j * m k l - m i k * m j l + m i l * m j k := by rfl

theorem pluckerQuad_perm {N : ℕ} (σ : Equiv.Perm (Fin N)) (m : NScheme N) (i j k l : Fin N) :
    pluckerQuad (m.perm σ) i j k l = pluckerQuad m (σ i) (σ j) (σ k) (σ l) := by rfl

theorem pluckerQuad_swap_12 {N : ℕ} (m : NScheme N) (i j k l : Fin N) :
    pluckerQuad m j i k l = -pluckerQuad m i j k l := by
  simp only [pluckerQuad]
  rw [m.skew i j]
  ring

theorem pluckerQuad_swap_23 {N : ℕ} (m : NScheme N) (i j k l : Fin N) :
    pluckerQuad m i k j l = -pluckerQuad m i j k l := by
  simp only [pluckerQuad]
  rw [m.skew j k]
  ring

theorem pluckerQuad_swap_34 {N : ℕ} (m : NScheme N) (i j k l : Fin N) :
    pluckerQuad m i j l k = -pluckerQuad m i j k l := by
  simp only [pluckerQuad]
  rw [m.skew k l]
  ring

theorem pluckerQuad_swap_pairs {N : ℕ} (m : NScheme N) (i j k l : Fin N) :
    pluckerQuad m k l i j = pluckerQuad m i j k l := by
  simp only [pluckerQuad, m.skew k i, m.skew l i, m.skew l j, m.skew k j]
  ring

theorem pluckerQuad_eq_zero_of_eq_12 {N : ℕ} (m : NScheme N) {i j k l : Fin N} (h : i = j) :
    pluckerQuad m i j k l = 0 := by
  subst h; simp only [pluckerQuad, NScheme.diag, zero_mul, zero_sub]
  ring

theorem pluckerQuad_eq_zero_of_eq_23 {N : ℕ} (m : NScheme N) {i j k l : Fin N} (h : j = k) :
    pluckerQuad m i j k l = 0 := by
  subst h; simp only [pluckerQuad, NScheme.diag]; ring

theorem pluckerQuad_eq_zero_of_eq_34 {N : ℕ} (m : NScheme N) {i j k l : Fin N} (h : k = l) :
    pluckerQuad m i j k l = 0 := by
  subst h; simp only [pluckerQuad, NScheme.diag]; ring

/-- Condition `(□)` (`\ref{square}`): all Grassmann–Plücker relations `μ_{ijkl} = 0` hold. -/
def HasSquare {N : ℕ} (m : NScheme N) : Prop :=
  ∀ i j k l : Fin N, i < j → j < k → k < l → pluckerQuad m i j k l = 0

private lemma pluckerQuad_eq_zero_of_swap_lt {N : ℕ} (m : NScheme N)
    (hs : ∀ i j k l : Fin N, i < j → j < k → k < l → pluckerQuad m i j k l = 0) :
    ∀ a b c d : Fin N, a ≤ b → c ≤ d → pluckerQuad m a b c d = 0 := by
  have step1 : ∀ x y z w : Fin N, x ≤ y → y ≤ z → z ≤ w → pluckerQuad m x y z w = 0 := by
    intro x y z w hxy hyz hzw
    rcases lt_or_eq_of_le hxy with hxy | rfl
    · rcases lt_or_eq_of_le hyz with hyz | rfl
      · rcases lt_or_eq_of_le hzw with hzw | rfl
        · exact hs x y z w hxy hyz hzw
        · exact pluckerQuad_eq_zero_of_eq_34 m rfl
      · exact pluckerQuad_eq_zero_of_eq_23 m rfl
    · exact pluckerQuad_eq_zero_of_eq_12 m rfl
  have step2 : ∀ x y z w : Fin N, x ≤ y → z ≤ w → y ≤ w → pluckerQuad m x y z w = 0 := by
    intro x y z w hxy hzw hyw
    rcases le_total y z with hyz | hzy
    · exact step1 x y z w hxy hyz hzw
    · rw [pluckerQuad_swap_23, neg_eq_zero]
      rcases le_total x z with hxz | hzx
      · exact step1 x z y w hxz hzy hyw
      · rw [pluckerQuad_swap_12, neg_eq_zero]
        exact step1 z x y w hzx hxy hyw
  intro a b c d hab hcd
  rcases le_total b d with hbd | hdb
  · exact step2 a b c d hab hcd hbd
  · rw [← pluckerQuad_swap_pairs]
    exact step2 c d a b hcd hab hdb

theorem hasSquare_iff_all {N : ℕ} (m : NScheme N) :
    HasSquare m ↔ ∀ i j k l : Fin N, pluckerQuad m i j k l = 0 := by
  constructor
  · intro hs i j k l
    rcases le_total i j with hij | hji <;> rcases le_total k l with hkl | hlk
    · exact pluckerQuad_eq_zero_of_swap_lt m hs i j k l hij hkl
    · rw [pluckerQuad_swap_34, neg_eq_zero]
      exact pluckerQuad_eq_zero_of_swap_lt m hs i j l k hij hlk
    · rw [pluckerQuad_swap_12, neg_eq_zero]
      exact pluckerQuad_eq_zero_of_swap_lt m hs j i k l hji hkl
    · rw [pluckerQuad_swap_12, pluckerQuad_swap_34, neg_neg]
      exact pluckerQuad_eq_zero_of_swap_lt m hs j i l k hji hlk
  · intro h i j k l _ _ _
    exact h i j k l

theorem HasSquare.perm {N : ℕ} {m : NScheme N} (hm : HasSquare m)
    (σ : Equiv.Perm (Fin N)) : HasSquare (m.perm σ) := by
  rw [hasSquare_iff_all] at hm ⊢
  intro i j k l
  exact hm (σ i) (σ j) (σ k) (σ l)

/-- Reduced Plücker condition `(⊠)` (`\ref{bsquare}`): `μ_{1, i, i+1, j} = 0` for all
`1 < i < i + 1 < j ≤ N` (0-indexed: `0 < i.val` and `i.val + 1 < j.val`). -/
def HasBsquare {N : ℕ} (m : NScheme N) : Prop :=
  ∀ (i j : Fin N), 0 < i.val → (hj : i.val + 1 < j.val) →
    pluckerQuad m ⟨0, Nat.zero_lt_of_lt j.isLt⟩ i ⟨i.val + 1, Nat.lt_trans hj j.isLt⟩ j = 0

/-- Triple `2`-adic condition `(⊛₂)` (`\ref{circledast2}`): not all three `padicValInt 2` of
`(a, b, c)` coincide. -/
def HasTripleCircledast2 (a b c : ℤ) : Prop :=
  ¬ (padicValInt 2 a = padicValInt 2 b ∧ padicValInt 2 a = padicValInt 2 c)

/-- Condition `(⊛₂)` on an `N`-scheme: every triple `i < j < k` satisfies `(⊛₂)`. -/
def HasCircledast2 {N : ℕ} (m : NScheme N) : Prop :=
  ∀ i j k : Fin N, i < j → j < k → HasTripleCircledast2 (m i j) (m i k) (m j k)

/-- Condition `(⊛₃)` (`\ref{circledast3}`): for every quadruple `i < j < k < l`, not all six
`padicValInt 3` coincide. -/
def HasCircledast3 {N : ℕ} (m : NScheme N) : Prop :=
  ∀ i j k l : Fin N, i < j → j < k → k < l →
    ¬ (padicValInt 3 (m i j) = padicValInt 3 (m i k) ∧
       padicValInt 3 (m i j) = padicValInt 3 (m j k) ∧
       padicValInt 3 (m i j) = padicValInt 3 (m i l) ∧
       padicValInt 3 (m i j) = padicValInt 3 (m j l) ∧
       padicValInt 3 (m i j) = padicValInt 3 (m k l))

/-- Common GCD `g_{123} = gcd(m_{12}, m_{13})` of the first three indices (or `1` if `N < 3`). -/
def g123 {N : ℕ} (m : NScheme N) : ℕ :=
  if h : 3 ≤ N then Int.gcd (m ⟨0, by omega⟩ ⟨1, by omega⟩) (m ⟨0, by omega⟩ ⟨2, by omega⟩)
  else 1

/-- Valuation `ν_l = ν_p(g_{123})`. -/
noncomputable def nuL (p : ℕ) {N : ℕ} (m : NScheme N) : ℕ :=
  padicValNat p (g123 m)

/-- Column minimal `p`-adic valuation `ν_{lj} = min_{1 ≤ i ≤ 3, i < j} ν_p(m_{ij})`.
This repairs the typo `1 ≤ i < min(3, j)` in Section 2.2 of the paper. -/
noncomputable def nuJ (p : ℕ) {N : ℕ} (m : NScheme N) (j : Fin N) : ℕ :=
  if h3 : 3 ≤ N then
    if j.val = 1 then padicValInt p (m ⟨0, by omega⟩ j)
    else if j.val = 2 then
      min (padicValInt p (m ⟨0, by omega⟩ j)) (padicValInt p (m ⟨1, by omega⟩ j))
    else if 3 ≤ j.val then
      min (padicValInt p (m ⟨0, by omega⟩ j))
        (min (padicValInt p (m ⟨1, by omega⟩ j)) (padicValInt p (m ⟨2, by omega⟩ j)))
    else 0
  else 0

/-- Column contribution `\toz(\mathbf{m}; p, j)` for `0 ≤ j < N`. -/
noncomputable def tozEntry {N : ℕ} (m : NScheme N) (p : ℕ) (j : Fin N) : ℚ :=
  if h : p.Prime ∧ 3 ≤ N ∧ 1 < g123 m ∧ p ∣ g123 m then
    if j.val = 0 then 0
    else if j.val = 1 then 1
    else if j.val = 2 then
      let v01 := padicValInt p (m ⟨0, by omega⟩ ⟨1, by omega⟩)
      let v02 := padicValInt p (m ⟨0, by omega⟩ ⟨2, by omega⟩)
      let v12 := padicValInt p (m ⟨1, by omega⟩ ⟨2, by omega⟩)
      if 0 < v02 ∧ v02 = v12 ∧ v02 = v01 then 1 else 0
    else
      let v0 := padicValInt p (m ⟨0, by omega⟩ j)
      let v1 := padicValInt p (m ⟨1, by omega⟩ j)
      let v2 := padicValInt p (m ⟨2, by omega⟩ j)
      if 0 < v0 ∧ v0 = v1 ∧ v0 = v2 ∧ v0 ≤ nuL p m then
        (p : ℚ) ^ ((v0 : ℤ) - (nuL p m : ℤ))
      else 0
  else 0

/-- The rational invariant `\toz(\mathbf{m}; p)`. -/
noncomputable def toz {N : ℕ} (m : NScheme N) (p : ℕ) : ℚ :=
  ∑ j : Fin N, tozEntry m p j

/-- Condition `(⊛)` (`\ref{circledast}`): `\toz(\mathbf{m}; p) < p` for every prime `p < N`. -/
def HasCircledast {N : ℕ} (m : NScheme N) : Prop :=
  ∀ p : ℕ, p.Prime → p < N → toz m p < (p : ℚ)

/-- Local `p`-adic realizability: for every `k ≥ 1`, there exist primitive vectors modulo `p ^ k`
solving the prescribed determinant equations `(v_i)_1 (v_j)_2 - (v_i)_2 (v_j)_1 = m_{ij}`. -/
def PAdicRealizable {N : ℕ} (m : NScheme N) (p : ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ v : Fin N → ZMod (p ^ k) × ZMod (p ^ k),
    (∀ i : Fin N, ¬ (p ∣ (v i).1.val ∧ p ∣ (v i).2.val)) ∧
      ∀ i j : Fin N, i < j → (v i).1 * (v j).2 - (v i).2 * (v j).1 = (m i j : ZMod (p ^ k))

theorem NScheme.allNonzero_def {N : ℕ} (m : NScheme N) :
    m.AllNonzero ↔ ∀ ⦃i j : Fin N⦄, i < j → m i j ≠ 0 := by rfl

theorem hasTriangle_def {N : ℕ} (m : NScheme N) :
    HasTriangle m ↔ ∀ i j k : Fin N, i < j → j < k →
      Int.gcd (m i j) (m i k) = Int.gcd (m i j) (m j k) ∧
        Int.gcd (m i j) (m j k) = Int.gcd (m i k) (m j k) := by rfl

theorem hasSquare_def {N : ℕ} (m : NScheme N) :
    HasSquare m ↔ ∀ i j k l : Fin N, i < j → j < k → k < l → pluckerQuad m i j k l = 0 := by rfl

theorem hasBsquare_def {N : ℕ} (m : NScheme N) :
    HasBsquare m ↔ ∀ (i j : Fin N), 0 < i.val → (hj : i.val + 1 < j.val) →
      pluckerQuad m ⟨0, Nat.zero_lt_of_lt j.isLt⟩ i ⟨i.val + 1, Nat.lt_trans hj j.isLt⟩ j = 0 := by
  rfl

theorem hasTripleCircledast2_def (a b c : ℤ) :
    HasTripleCircledast2 a b c ↔
      ¬ (padicValInt 2 a = padicValInt 2 b ∧ padicValInt 2 a = padicValInt 2 c) := by rfl

theorem hasCircledast2_def {N : ℕ} (m : NScheme N) :
    HasCircledast2 m ↔
      ∀ i j k : Fin N, i < j → j < k → HasTripleCircledast2 (m i j) (m i k) (m j k) := by rfl

theorem hasCircledast3_def {N : ℕ} (m : NScheme N) :
    HasCircledast3 m ↔
      ∀ i j k l : Fin N, i < j → j < k → k < l →
        ¬ (padicValInt 3 (m i j) = padicValInt 3 (m i k) ∧
           padicValInt 3 (m i j) = padicValInt 3 (m j k) ∧
           padicValInt 3 (m i j) = padicValInt 3 (m i l) ∧
           padicValInt 3 (m i j) = padicValInt 3 (m j l) ∧
           padicValInt 3 (m i j) = padicValInt 3 (m k l)) := by rfl

theorem g123_def {N : ℕ} (m : NScheme N) :
    g123 m = if h : 3 ≤ N then
      Int.gcd (m ⟨0, by omega⟩ ⟨1, by omega⟩) (m ⟨0, by omega⟩ ⟨2, by omega⟩) else 1 := by rfl

theorem g123_eq_of_le {N : ℕ} (m : NScheme N) (h : 3 ≤ N) :
    g123 m = Int.gcd (m ⟨0, by omega⟩ ⟨1, by omega⟩) (m ⟨0, by omega⟩ ⟨2, by omega⟩) := by
  simp [g123_def, h]

theorem nuL_def (p : ℕ) {N : ℕ} (m : NScheme N) :
    nuL p m = padicValNat p (g123 m) := by rfl

theorem nuJ_def (p : ℕ) {N : ℕ} (m : NScheme N) (j : Fin N) :
    nuJ p m j = if h3 : 3 ≤ N then
      if j.val = 1 then padicValInt p (m ⟨0, by omega⟩ j)
      else if j.val = 2 then
        min (padicValInt p (m ⟨0, by omega⟩ j)) (padicValInt p (m ⟨1, by omega⟩ j))
      else if 3 ≤ j.val then
        min (padicValInt p (m ⟨0, by omega⟩ j))
          (min (padicValInt p (m ⟨1, by omega⟩ j)) (padicValInt p (m ⟨2, by omega⟩ j)))
      else 0
    else 0 := by rfl

theorem tozEntry_def {N : ℕ} (m : NScheme N) (p : ℕ) (j : Fin N) :
    tozEntry m p j =
      if h : p.Prime ∧ 3 ≤ N ∧ 1 < g123 m ∧ p ∣ g123 m then
        if j.val = 0 then 0
        else if j.val = 1 then 1
        else if j.val = 2 then
          let v01 := padicValInt p (m ⟨0, by omega⟩ ⟨1, by omega⟩)
          let v02 := padicValInt p (m ⟨0, by omega⟩ ⟨2, by omega⟩)
          let v12 := padicValInt p (m ⟨1, by omega⟩ ⟨2, by omega⟩)
          if 0 < v02 ∧ v02 = v12 ∧ v02 = v01 then 1 else 0
        else
          let v0 := padicValInt p (m ⟨0, by omega⟩ j)
          let v1 := padicValInt p (m ⟨1, by omega⟩ j)
          let v2 := padicValInt p (m ⟨2, by omega⟩ j)
          if 0 < v0 ∧ v0 = v1 ∧ v0 = v2 ∧ v0 ≤ nuL p m then
            (p : ℚ) ^ ((v0 : ℤ) - (nuL p m : ℤ))
          else 0
      else 0 := by rfl

theorem toz_def {N : ℕ} (m : NScheme N) (p : ℕ) :
    toz m p = ∑ j : Fin N, tozEntry m p j := by rfl

theorem hasCircledast_def {N : ℕ} (m : NScheme N) :
    HasCircledast m ↔ ∀ p : ℕ, p.Prime → p < N → toz m p < (p : ℚ) := by rfl

theorem pAdicRealizable_def {N : ℕ} (m : NScheme N) (p : ℕ) :
    PAdicRealizable m p ↔
      ∀ k : ℕ, 1 ≤ k → ∃ v : Fin N → ZMod (p ^ k) × ZMod (p ^ k),
        (∀ i : Fin N, ¬ (p ∣ (v i).1.val ∧ p ∣ (v i).2.val)) ∧
          ∀ i j : Fin N, i < j →
            (v i).1 * (v j).2 - (v i).2 * (v j).1 = (m i j : ZMod (p ^ k)) := by rfl

theorem toz_eq_zero_of_not {N : ℕ} (m : NScheme N) {p : ℕ}
    (h : ¬ (p.Prime ∧ 3 ≤ N ∧ 1 < g123 m ∧ p ∣ g123 m)) : toz m p = 0 := by
  simp [toz_def, tozEntry_def, h]

theorem tozEntry_nonneg {N : ℕ} (m : NScheme N) (p : ℕ) (j : Fin N) :
    0 ≤ tozEntry m p j := by
  rw [tozEntry_def]
  dsimp only
  split_ifs <;> first | exact le_rfl | exact zero_le_one | exact zpow_nonneg (Nat.cast_nonneg _) _

theorem tozEntry_le_one {N : ℕ} (m : NScheme N) {p : ℕ} (hp : p.Prime) (j : Fin N) :
    tozEntry m p j ≤ 1 := by
  rw [tozEntry_def]
  dsimp only
  split_ifs with h h0 h1 h2 hc hc'
  · exact zero_le_one
  · exact le_rfl
  · exact le_rfl
  · exact zero_le_one
  · have hp1 : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.one_lt.le
    have hexp : ((padicValInt p (m ⟨0, by omega⟩ j) : ℤ) - (nuL p m : ℤ)) ≤ 0 := by
      have hle := hc'.2.2.2
      omega
    exact zpow_le_one_of_nonpos₀ hp1 hexp
  · exact zero_le_one
  · exact zero_le_one

theorem toz_nonneg {N : ℕ} (m : NScheme N) (p : ℕ) : 0 ≤ toz m p := by
  rw [toz_def]
  exact Finset.sum_nonneg fun j _ ↦ tozEntry_nonneg m p j

theorem toz_le_sub_one {N : ℕ} (hN : 1 ≤ N) (m : NScheme N) {p : ℕ} (hp : p.Prime) :
    toz m p ≤ (N : ℚ) - 1 := by
  rw [toz_def]
  let i0 : Fin N := ⟨0, hN⟩
  have hsum : ∑ j : Fin N, tozEntry m p j =
      tozEntry m p i0 + ∑ j ∈ Finset.univ.erase i0, tozEntry m p j :=
    (Finset.add_sum_erase Finset.univ (tozEntry m p) (Finset.mem_univ i0)).symm
  have h0 : tozEntry m p i0 = 0 := by simp [tozEntry_def, i0]
  have hle : ∑ j ∈ Finset.univ.erase i0, tozEntry m p j ≤
      ∑ _j ∈ Finset.univ.erase i0, (1 : ℚ) :=
    Finset.sum_le_sum fun j _ ↦ tozEntry_le_one m hp j
  have hcard : (Finset.univ.erase i0).card = N - 1 := by
    simp [Finset.card_erase_of_mem (Finset.mem_univ i0)]
  rw [hsum, h0, zero_add]
  refine hle.trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard, Nat.cast_sub hN, Nat.cast_one]

theorem PAdicRealizable.perm {N : ℕ} {m : NScheme N} {p : ℕ} (hm : PAdicRealizable m p)
    (σ : Equiv.Perm (Fin N)) : PAdicRealizable (m.perm σ) p := by
  rw [pAdicRealizable_def] at hm ⊢
  intro k hk
  obtain ⟨v, hv1, hv2⟩ := hm k hk
  refine ⟨fun i ↦ v (σ i), fun i ↦ hv1 (σ i), fun i j hij ↦ ?_⟩
  rw [NScheme.perm_apply]
  rcases lt_or_gt_of_ne (fun h ↦ hij.ne (σ.injective h)) with hlt | hgt
  · exact hv2 (σ i) (σ j) hlt
  · have h := hv2 (σ j) (σ i) hgt
    rw [m.skew (σ j) (σ i)]
    push_cast
    rw [← h]
    ring

end Papers.arxiv_2508_16323
