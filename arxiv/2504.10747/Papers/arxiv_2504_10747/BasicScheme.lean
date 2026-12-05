module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennady Khalimov, Yevgen Kotukh,
   "Encryption scheme based on Automorphism Group of Hermitian Function Field with Homomorphic
   Encryption", arXiv:2504.10747, https://arxiv.org/abs/2504.10747. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_10747.TripleGroup
public import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.Finite.PowAddSelf

/-!
# Logarithmic Signatures, Random Covers, and the Basic Encryption Scheme

Formalizes covers, tame logarithmic signatures, and the analysis of the basic Hermitian MST3
encryption scheme from `paper.md` L72–120 of arXiv:2504.10747 (*Encryption scheme based on
Automorphism Group of Hermitian Function Field with Homomorphic Encryption* by Gennady Khalimov
and Yevgen Kotukh):

* `Papers.arxiv_2504_10747.BlockIndex`, `evalMulCover`, `evalAddCover`: random covers of type
  `(r₁, …, r_s)` and their ordered group/additive evaluation maps, together with the general
  telescoping conjugation identity `evalMulCover_telescoping`.
* `Papers.arxiv_2504_10747.AddLogSignature`: tame (invertible) additive logarithmic signatures,
  exact index-space cardinality `∏ i, r_i = |A|`, and mixed-radix identification with `ZMod |A|`.
* `Papers.arxiv_2504_10747.basicScheme_sequential_recovery` and
  `basicScheme_attack_complexity_eq`: formalization of the sequential key-recovery attack on the
  basic scheme in `q² + q` evaluations (`paper.md` L117–119), strictly below `q³` for `q ≥ 2`.

## Formalization Notes

* `not_isMulHom_basicF1`, `not_closed_zeroTraceSlice`, `basicF2_not_mem_hermitianParam`,
  `not_isMulHom_basicF2`, and `subfield_nonzero_not_mem_hermitianTraceZero`: verify the literal
  discrepancies in the basic scheme presentation (`paper.md` L79, L85, L87) where `f₁` and `f₂`
  are called homomorphisms on `H(P_∞)` and `b_{ij(2)}` is written as lying in `F_q` rather than
  the `q`-element trace-zero subgroup `{c ∈ F_{q²} | c^q + c = 0}`.
-/

public section

namespace Papers.arxiv_2504_10747

section CoversAndLogSignatures

/-- Index space `∏ i : Fin s, Fin (r i)` for a cover or logarithmic signature of type
`(r₀, …, r_{s-1})`. -/
abbrev BlockIndex {s : ℕ} (r : Fin s → ℕ) : Type :=
  ∀ i : Fin s, Fin (r i)

/-- Cardinality of `BlockIndex r` equals `∏ i, r i`. -/
theorem natCard_blockIndex {s : ℕ} (r : Fin s → ℕ) :
    Nat.card (BlockIndex r) = ∏ i : Fin s, r i := by
  rw [Nat.card_eq_fintype_card, Fintype.card_pi]
  simp

/-- Ordered group product `A₀(q₀) · A₁(q₁) · … · A_{s-1}(q_{s-1})` of a multiplicative cover
`A` evaluated at index tuple `q`. -/
def evalMulCover {G : Type*} [Monoid G] {s : ℕ} {r : Fin s → ℕ}
    (A : ∀ i : Fin s, Fin (r i) → G) (q : BlockIndex r) : G :=
  ((List.finRange s).map fun i ↦ A i (q i)).prod

/-- Applying a monoid homomorphism commutes with `evalMulCover`. -/
theorem map_evalMulCover {G H : Type*} [Monoid G] [Monoid H] (φ : G →* H) {s : ℕ} {r : Fin s → ℕ}
    (A : ∀ i : Fin s, Fin (r i) → G) (q : BlockIndex r) :
    φ (evalMulCover A q) = evalMulCover (fun i j ↦ φ (A i j)) q := by
  unfold evalMulCover
  rw [map_list_prod, List.map_map]
  rfl

/-- Telescoping conjugation identity for ordered list products: if `m_i = t_i⁻¹ * x_i * t_{i+1}`
for `i < s`, then `∏_{i=0}^{s-1} m_i = t_0⁻¹ * (∏_{i=0}^{s-1} x_i) * t_s`. -/
theorem listProd_telescoping {G : Type*} [Group G] :
    ∀ {s : ℕ} (t : Fin (s + 1) → G) (x : Fin s → G),
      ((List.finRange s).map fun i ↦ (t i.castSucc)⁻¹ * x i * t i.succ).prod =
        (t 0)⁻¹ * ((List.finRange s).map x).prod * t (Fin.last s)
  | 0, t, _ => by simp
  | s + 1, t, x => by
    have hsplit : List.finRange (s + 1) = 0 :: (List.finRange s).map Fin.succ :=
      List.finRange_succ
    rw [hsplit, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
      List.map_map, List.map_map]
    have ih := listProd_telescoping (fun i : Fin (s + 1) ↦ t i.succ) (fun i : Fin s ↦ x i.succ)
    have h1 : (fun i : Fin s ↦ (t i.succ.castSucc)⁻¹ * x i.succ * t i.succ.succ) =
        (fun i : Fin s ↦ (t i.castSucc.succ)⁻¹ * x i.succ * t i.succ.succ) := by
      funext i
      rw [Fin.succ_castSucc]
    change (t (0 : Fin (s + 1)).castSucc)⁻¹ * x 0 * t (0 : Fin (s + 1)).succ *
        ((List.finRange s).map (fun i : Fin s ↦
          (t i.succ.castSucc)⁻¹ * x i.succ * t i.succ.succ)).prod =
      (t 0)⁻¹ * (x 0 * ((List.finRange s).map (fun i : Fin s ↦ x i.succ)).prod) *
        t (Fin.last (s + 1))
    rw [h1, ih]
    have h0 : (0 : Fin (s + 1)).castSucc = (0 : Fin (s + 2)) := rfl
    have h0s : (0 : Fin (s + 1)).succ = (0 : Fin (s + 1)).succ := rfl
    have hlast : (Fin.last s).succ = Fin.last (s + 1) := rfl
    rw [h0, hlast]
    group

/-- Telescoping conjugation identity for multiplicative covers: if
`H i j = (t i.castSucc)⁻¹ * M i j * t i.succ`, then
`evalMulCover H q = (t 0)⁻¹ * evalMulCover M q * t (Fin.last s)`. -/
theorem evalMulCover_telescoping {G : Type*} [Group G] {s : ℕ} {r : Fin s → ℕ}
    (t : Fin (s + 1) → G) (M : ∀ i : Fin s, Fin (r i) → G) (q : BlockIndex r) :
    evalMulCover (fun i j ↦ (t i.castSucc)⁻¹ * M i j * t i.succ) q =
      (t 0)⁻¹ * evalMulCover M q * t (Fin.last s) :=
  listProd_telescoping t (fun i ↦ M i (q i))

/-- Pointwise congruence for `evalMulCover`. -/
theorem evalMulCover_congr {G : Type*} [Monoid G] {s : ℕ} {r : Fin s → ℕ}
    {A A' : ∀ i : Fin s, Fin (r i) → G} {q q' : BlockIndex r}
    (h : ∀ i : Fin s, A i (q i) = A' i (q' i)) :
    evalMulCover A q = evalMulCover A' q' := by
  unfold evalMulCover
  congr 1
  exact List.map_congr_left fun i _ ↦ h i

/-- Closure of a subgroup under `evalMulCover`. -/
theorem evalMulCover_mem_subgroup {G : Type*} [Group G] (H : Subgroup G) {s : ℕ} {r : Fin s → ℕ}
    {A : ∀ i : Fin s, Fin (r i) → G} {q : BlockIndex r} (h : ∀ i : Fin s, A i (q i) ∈ H) :
    evalMulCover A q ∈ H := by
  unfold evalMulCover
  refine Subgroup.list_prod_mem H fun g hg ↦ ?_
  rcases List.mem_map.mp hg with ⟨i, _, rfl⟩
  exact h i

/-- Evaluation of a cover of `AffineTripleBase K` whose factors all have `a = 1`. -/
theorem evalMulCover_affineBase_of_a_eq_one {K : Type*} [Field K] {s : ℕ} {r : Fin s → ℕ}
    {A : ∀ i : Fin s, Fin (r i) → AffineTripleBase K} {q : BlockIndex r}
    (ha : ∀ i : Fin s, (A i (q i)).a = 1) :
    evalMulCover A q = ⟨1, ∑ i : Fin s, (A i (q i)).b⟩ := by
  unfold evalMulCover
  rw [AffineTripleBase.listProd_of_a_eq_one]
  · simp only [List.map_map, Function.comp_def, ← Fin.sum_univ_def]
  · intro g hg
    rcases List.mem_map.mp hg with ⟨i, _, rfl⟩
    exact ha i

/-- Evaluation of a cover of `HermitianCircle K p n` whose factors all have `a = 1`. -/
theorem evalMulCover_circle_of_a_eq_one {K : Type*} [Field K] {p n s : ℕ} {r : Fin s → ℕ}
    {A : ∀ i : Fin s, Fin (r i) → HermitianCircle K p n} {q : BlockIndex r}
    (ha : ∀ i : Fin s, (A i (q i)).toTriple.a = 1) :
    evalMulCover A q =
      ⟨⟨1, ∑ i : Fin s, (A i (q i)).toTriple.b, ∑ i : Fin s, (A i (q i)).toTriple.c⟩⟩ := by
  unfold evalMulCover
  rw [HermitianCircle.listProd_of_a_eq_one]
  · simp only [List.map_map, Function.comp_def, ← Fin.sum_univ_def]
  · intro g hg
    rcases List.mem_map.mp hg with ⟨i, _, rfl⟩
    exact ha i

/-- Sum `∑ i, B i (q i)` of an additive cover `B` evaluated at index tuple `q`. -/
def evalAddCover {A : Type*} [AddCommMonoid A] {s : ℕ} {r : Fin s → ℕ}
    (B : ∀ i : Fin s, Fin (r i) → A) (q : BlockIndex r) : A :=
  ∑ i : Fin s, B i (q i)

/-- Explicit sum formula for `evalAddCover`. -/
theorem evalAddCover_eq_sum {A : Type*} [AddCommMonoid A] {s : ℕ} {r : Fin s → ℕ}
    (B : ∀ i : Fin s, Fin (r i) → A) (q : BlockIndex r) :
    evalAddCover B q = ∑ i : Fin s, B i (q i) := by rfl

/-- A **tame (simple) additive logarithmic signature** of type `(r₀, …, r_{s-1})` for an additive
commutative monoid `A`: a block table whose sum map `BlockIndex r → A` is bijective with an
explicit inverse `decode` (`paper.md` L79, L106, L113, L194, L200). -/
structure AddLogSignature (A : Type*) [AddCommMonoid A] {s : ℕ} (r : Fin s → ℕ) where
  /-- Block table `B_i = (b_{i, j})_{j < r_i}`. -/
  block : ∀ i : Fin s, Fin (r i) → A
  /-- Explicit inversion map `β⁻¹ : A → BlockIndex r`. -/
  decode : A → BlockIndex r
  /-- Left-inverse correctness: `decode (evalAddCover block q) = q`. -/
  decode_eval : ∀ q : BlockIndex r, decode (evalAddCover block q) = q
  /-- Right-inverse correctness: `evalAddCover block (decode a) = a`. -/
  eval_decode : ∀ a : A, evalAddCover block (decode a) = a

namespace AddLogSignature

variable {A : Type*} [AddCommMonoid A] {s : ℕ} {r : Fin s → ℕ}

/-- The bijection `BlockIndex r ≃ A` induced by a tame additive logarithmic signature. -/
def equiv (β : AddLogSignature A r) : BlockIndex r ≃ A where
  toFun := evalAddCover β.block
  invFun := β.decode
  left_inv := β.decode_eval
  right_inv := β.eval_decode

/-- `evalAddCover β.block` is bijective for any tame logarithmic signature `β`. -/
theorem bijective_eval (β : AddLogSignature A r) :
    Function.Bijective (evalAddCover β.block) :=
  β.equiv.bijective

/-- The index space of a tame additive logarithmic signature for `A` has cardinality `|A|`. -/
theorem natCard_blockIndex_eq (β : AddLogSignature A r) :
    Nat.card (BlockIndex r) = Nat.card A :=
  Nat.card_congr β.equiv

/-- Identification of the index space of `β` with `ZMod (Nat.card A)` (`paper.md` L91, L170). -/
noncomputable def zmodEquiv [Finite A] [Nonempty A] (β : AddLogSignature A r) :
    BlockIndex r ≃ ZMod (Nat.card A) := by
  have : NeZero (Nat.card A) := ⟨Nat.card_pos.ne'⟩
  have : Fintype A := Fintype.ofFinite A
  exact β.equiv.trans ((Fintype.equivFin A).trans
    ((Fin.castOrderIso (Nat.card_eq_fintype_card.symm)).toEquiv.trans (ZMod.finEquiv _).toEquiv))

/-- Construct a 1-block tame additive logarithmic signature from any equivalence `Fin m ≃ A`. -/
def ofEquiv {m : ℕ} (e : Fin m ≃ A) : AddLogSignature A (fun _ : Fin 1 ↦ m) where
  block _ j := e j
  decode a _ := e.symm a
  decode_eval q := by
    funext i
    fin_cases i
    simp [evalAddCover]
  eval_decode a := by
    simp [evalAddCover]

/-- Construct a 2-block tame additive logarithmic signature of type `(m₁, m₂)` from an additive
product splitting `A ≃+ A₁ × A₂` with `Fin m₁ ≃ A₁` and `Fin m₂ ≃ A₂`. -/
def ofAddProdEquiv {A₁ A₂ : Type*} [AddCommMonoid A₁] [AddCommMonoid A₂]
    {m₁ m₂ : ℕ} (φ : A ≃+ A₁ × A₂) (e₁ : Fin m₁ ≃ A₁) (e₂ : Fin m₂ ≃ A₂) :
    AddLogSignature A ![m₁, m₂] where
  block
    | ⟨0, _⟩, j => φ.symm (e₁ j, 0)
    | ⟨1, _⟩, j => φ.symm (0, e₂ j)
  decode a
    | ⟨0, _⟩ => e₁.symm (φ a).1
    | ⟨1, _⟩ => e₂.symm (φ a).2
  decode_eval q := by
    funext i
    fin_cases i
    · dsimp only
      rw [evalAddCover_eq_sum, Fin.sum_univ_two]
      simp only [map_add, AddEquiv.apply_symm_apply, Prod.fst_add, add_zero]
      exact e₁.symm_apply_apply (q 0)
    · dsimp only
      rw [evalAddCover_eq_sum, Fin.sum_univ_two]
      simp only [map_add, AddEquiv.apply_symm_apply, Prod.snd_add, zero_add]
      exact e₂.symm_apply_apply (q 1)
  eval_decode a := by
    simp only [evalAddCover, Fin.sum_univ_two, ← map_add]
    have hpair : (e₁ (e₁.symm (φ a).1), (0 : A₂)) + ((0 : A₁), e₂ (e₂.symm (φ a).2)) = φ a := by
      ext <;> simp
    rw [hpair, AddEquiv.symm_apply_apply]

end AddLogSignature

end CoversAndLogSignatures

section BasicSchemeDiscrepancies

variable {K : Type*} [Field K] {p n : ℕ}

/-- The map `f₁(S(a₁, a₂, a₃)) = S(1, a₂, a₂^{q+1}/2)` from Step 4 of the basic scheme
(`paper.md` L85). -/
def basicF1 (g : HermitianTriple K p n) : HermitianTriple K p n :=
  ⟨1, g.b, g.b ^ (p ^ n + 1) / 2⟩

/-- The map `f₂(S(a₁, a₂, a₃)) = S(1, 0, a₂)` from Step 6 of the basic scheme
(`paper.md` L87). -/
def basicF2 (g : HermitianTriple K p n) : HermitianTriple K p n :=
  ⟨1, 0, g.b⟩

/-- Formalization Note (`paper.md` L85): `f₁` is not a group homomorphism on `H(P_∞)` (even when
restricted to elements of the form `S(a₁, a₂, a₂^{q+1}/2)`), whenever `Nat.card K = q²` and
`(2 : K) ≠ 0`. -/
theorem not_isMulHom_basicF1 [ExpChar K p] [Finite K]
    (hK : Nat.card K = (p ^ n) ^ 2) (h2 : (2 : K) ≠ 0) :
    ∃ x y : HermitianTriple K p n,
      x ∈ hermitianParamSubgroup K p n hK ∧
      y ∈ hermitianParamSubgroup K p n hK ∧
      x.c = x.b ^ (p ^ n + 1) / 2 ∧
      y.c = y.b ^ (p ^ n + 1) / 2 ∧
      basicF1 (x * y) ≠ basicF1 x * basicF1 y := by
  have h2pow : (2 : K) ^ (p ^ n) = 2 := by
    have h2eq : (2 : K) = 1 + 1 := by ring
    rw [h2eq, add_pow_expChar_pow, one_pow]
  let x : HermitianTriple K p n := ⟨1, 1, (2 : K)⁻¹⟩
  let y : HermitianTriple K p n := ⟨Units.mk0 (-1) (neg_ne_zero.mpr one_ne_zero), 0, 0⟩
  have hx : x ∈ hermitianParamSubgroup K p n hK := by
    rw [mem_hermitianParamSubgroup]
    dsimp only [x]
    rw [inv_pow, h2pow, one_pow]
    field_simp [h2]
    ring
  have hy : y ∈ hermitianParamSubgroup K p n hK := by
    have hq : p ^ n ≠ 0 := (expChar_pow_pos K p n).ne'
    rw [mem_hermitianParamSubgroup]
    dsimp only [y]
    simp [zero_pow hq]
  have hxc : x.c = x.b ^ (p ^ n + 1) / 2 := by
    dsimp only [x]
    simp [div_eq_mul_inv]
  have hyc : y.c = y.b ^ (p ^ n + 1) / 2 := by
    dsimp only [y]
    simp [zero_pow (Nat.succ_ne_zero _)]
  refine ⟨x, y, hx, hy, hxc, hyc, ?_⟩
  intro heq
  have hb := congrArg HermitianTriple.b heq
  simp only [basicF1, HermitianTriple.mul_b, x, y, Units.val_mk0, Units.val_one, mul_one,
    add_zero] at hb
  apply h2
  linear_combination -hb

/-- Formalization Note (`paper.md` L85): the zero-trace slice
`{S(a₁, a₂, a₂^{q+1}/2) ∈ H(P_∞)}` is not even closed under multiplication in `H(P_∞)` in odd
characteristic. -/
theorem not_closed_zeroTraceSlice [ExpChar K p] [Finite K]
    (hK : Nat.card K = (p ^ n) ^ 2) (h2 : (2 : K) ≠ 0) :
    ∃ x y : HermitianTriple K p n,
      x ∈ hermitianParamSubgroup K p n hK ∧
      y ∈ hermitianParamSubgroup K p n hK ∧
      x.c = x.b ^ (p ^ n + 1) / 2 ∧
      y.c = y.b ^ (p ^ n + 1) / 2 ∧
      (x * y).c ≠ (x * y).b ^ (p ^ n + 1) / 2 := by
  obtain ⟨c₀, hc₀_ne, hc₀_eq⟩ :=
    TauCeti.FiniteField.exists_ne_zero_add_neg_one_pow_mul_pow_eq_zero (K := K) (p := p) (n := n)
      hK 0
  simp only [pow_zero, one_mul] at hc₀_eq
  have hc₀_q : c₀ ^ (p ^ n) = -c₀ := by linear_combination hc₀_eq
  have h2pow : (2 : K) ^ (p ^ n) = 2 := by
    have h2eq : (2 : K) = 1 + 1 := by ring
    rw [h2eq, add_pow_expChar_pow, one_pow]
  let x : HermitianTriple K p n := ⟨1, 1, (1 : K) ^ (p ^ n + 1) / 2⟩
  let y : HermitianTriple K p n := ⟨1, c₀, c₀ ^ (p ^ n + 1) / 2⟩
  have hx : x ∈ hermitianParamSubgroup K p n hK := by
    rw [mem_hermitianParamSubgroup]
    dsimp only [x]
    rw [div_pow, one_pow, h2pow]
    field_simp [h2]
    ring
  have hy : y ∈ hermitianParamSubgroup K p n hK := by
    have hpow : (c₀ ^ (p ^ n + 1)) ^ (p ^ n) = c₀ ^ (p ^ n + 1) := by
      rw [← pow_mul, add_mul, one_mul, pow_add, ← sq, pow_sq_eq_self_of_natCard hK, ← pow_succ']
    rw [mem_hermitianParamSubgroup]
    dsimp only [y]
    rw [div_pow, hpow, h2pow]
    field_simp [h2]
    ring
  refine ⟨x, y, hx, hy, rfl, rfl, ?_⟩
  simp only [x, y, HermitianTriple.mul_c, HermitianTriple.mul_b, Units.val_one, one_pow, one_mul,
    mul_one]
  intro heq
  have hmul : (2 : K) * (1 / 2 + c₀ ^ (p ^ n) + c₀ ^ (p ^ n + 1) / 2) =
      (2 : K) * ((1 + c₀) ^ (p ^ n + 1) / 2) := congrArg ((2 : K) * ·) heq
  have hexp : (1 + c₀) ^ (p ^ n + 1) = 1 + c₀ ^ (p ^ n) + c₀ + c₀ ^ (p ^ n + 1) := by
    rw [pow_succ, add_pow_expChar_pow, one_pow, pow_succ]
    ring
  field_simp [h2] at hmul
  rw [hexp, hc₀_q] at hmul
  apply hc₀_ne
  have h2c : (2 : K) * c₀ = 0 := by linear_combination -hmul
  exact (mul_eq_zero.mp h2c).resolve_left h2

/-- Formalization Note (`paper.md` L87): `f₂(S(a₁, a₂, a₂^{q+1}/2)) = S(1, 0, a₂)` does not map
`H(P_∞)` into `H(P_∞)` in odd characteristic, nor is it a group homomorphism. -/
theorem basicF2_not_mem_and_not_isMulHom [ExpChar K p] [Finite K]
    (hK : Nat.card K = (p ^ n) ^ 2) (h2 : (2 : K) ≠ 0) :
    (∃ x : HermitianTriple K p n,
      x ∈ hermitianParamSubgroup K p n hK ∧
      basicF2 x ∉ hermitianParamSubgroup K p n hK) ∧
    (∃ x y : HermitianTriple K p n,
      x ∈ hermitianParamSubgroup K p n hK ∧
      y ∈ hermitianParamSubgroup K p n hK ∧
      basicF2 (x * y) ≠ basicF2 x * basicF2 y) := by
  have h2pow : (2 : K) ^ (p ^ n) = 2 := by
    have h2eq : (2 : K) = 1 + 1 := by ring
    rw [h2eq, add_pow_expChar_pow, one_pow]
  let x : HermitianTriple K p n := ⟨1, 1, (2 : K)⁻¹⟩
  let y : HermitianTriple K p n := ⟨Units.mk0 (-1) (neg_ne_zero.mpr one_ne_zero), 0, 0⟩
  have hx : x ∈ hermitianParamSubgroup K p n hK := by
    rw [mem_hermitianParamSubgroup]
    dsimp only [x]
    rw [inv_pow, h2pow, one_pow]
    field_simp [h2]
    ring
  have hy : y ∈ hermitianParamSubgroup K p n hK := by
    have hq : p ^ n ≠ 0 := (expChar_pow_pos K p n).ne'
    rw [mem_hermitianParamSubgroup]
    dsimp only [y]
    simp [zero_pow hq]
  refine ⟨⟨x, hx, ?_⟩, ⟨x, y, hx, hy, ?_⟩⟩
  · rw [mem_hermitianParamSubgroup]
    dsimp only [basicF2, x]
    rw [one_pow, zero_pow (Nat.succ_ne_zero _)]
    intro heq
    exact h2 (by linear_combination heq)
  · intro heq
    have hc := congrArg HermitianTriple.c heq
    have hq : p ^ n ≠ 0 := (expChar_pow_pos K p n).ne'
    simp only [basicF2, HermitianTriple.mul_c, HermitianTriple.mul_b, x, y, Units.val_mk0,
      Units.val_one, one_pow, mul_one, zero_pow hq, mul_zero, add_zero] at hc
    apply h2
    linear_combination -hc

/-- Formalization Note (`paper.md` L79): any nonzero element `b` of the fixed subfield `F_q`
(`b ^ q = b`) fails `b ^ q + b = 0` in odd characteristic, so `S(1, 0, b) ∉ H(P_∞)`. -/
theorem subfield_nonzero_not_mem_hermitianTraceZero [ExpChar K p]
    (h2 : (2 : K) ≠ 0) {b : K} (hb_sub : b ^ (p ^ n) = b) (hb_ne : b ≠ 0) :
    b ∉ hermitianTraceZero K p n := by
  intro hmem
  rw [mem_hermitianTraceZero, hb_sub] at hmem
  have h2b : (2 : K) * b = 0 := by linear_combination hmem
  exact (mul_eq_zero.mp h2b).elim h2 hb_ne

end BasicSchemeDiscrepancies

section BasicSchemeSequentialAttack

/-- Decoupled ciphertext-leakage model of the basic encryption scheme (`paper.md` L99–119):
`y₃` depends solely on `Q₁` and `y₄` depends solely on `Q₂`. -/
structure BasicSchemeLeakModel {s₁ s₂ : ℕ} (r₁ : Fin s₁ → ℕ) (r₂ : Fin s₂ → ℕ) (Y₃ Y₄ : Type*) where
  /-- Publicly computable map `Q₁ ↦ y₃ = f₁(a₁'(Q₁))` (independent of `Q₂`). -/
  evalY3 : BlockIndex r₁ → Y₃
  /-- Publicly computable map `Q₂ ↦ y₄ = f₂(a₂'(Q₂))` (independent of `Q₁`). -/
  evalY4 : BlockIndex r₂ → Y₄

/-- Sequential brute-force key recovery on the basic scheme (`paper.md` L117–119): given
`(y₃, y₄)` with `y₃ = evalY3 Q₁` and `y₄ = evalY4 Q₂`, scanning `BlockIndex r₁` independently of
`BlockIndex r₂` recovers the exact key `(Q₁, Q₂)` when `evalY3` and `evalY4` are injective, with
total search effort `|BlockIndex r₁| + |BlockIndex r₂|`. -/
theorem basicScheme_sequential_recovery {s₁ s₂ : ℕ} {r₁ : Fin s₁ → ℕ} {r₂ : Fin s₂ → ℕ}
    {Y₃ Y₄ : Type*}
    (M : BasicSchemeLeakModel r₁ r₂ Y₃ Y₄)
    (h3 : Function.Injective M.evalY3) (h4 : Function.Injective M.evalY4)
    (Q₁ : BlockIndex r₁) (Q₂ : BlockIndex r₂) :
    ({Q₁' : BlockIndex r₁ | M.evalY3 Q₁' = M.evalY3 Q₁} = {Q₁} ∧
      {Q₂' : BlockIndex r₂ | M.evalY4 Q₂' = M.evalY4 Q₂} = {Q₂}) ∧
      (Finset.univ : Finset (BlockIndex r₁)).card + (Finset.univ : Finset (BlockIndex r₂)).card =
        (∏ i, r₁ i) + (∏ i, r₂ i) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · ext Q₁'
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact h3.eq_iff
  · ext Q₂'
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact h4.eq_iff
  · simp [Fintype.card_pi]

/-- When `β₁` is a logarithmic signature of `K` (order `q²`) and `β₂` is a logarithmic signature
of `hermitianTraceZero K p n` (order `q`), the sequential key-recovery attack complexity of the
basic scheme equals `q² + q` (`paper.md` L119). -/
theorem basicScheme_attack_complexity_eq {K : Type*} [Field K] {p n s₁ s₂ : ℕ}
    [ExpChar K p] (hK : Nat.card K = (p ^ n) ^ 2)
    {r₁ : Fin s₁ → ℕ} {r₂ : Fin s₂ → ℕ}
    (β₁ : AddLogSignature K r₁) (β₂ : AddLogSignature (hermitianTraceZero K p n) r₂) :
    Nat.card (BlockIndex r₁) + Nat.card (BlockIndex r₂) = (p ^ n) ^ 2 + p ^ n := by
  rw [β₁.natCard_blockIndex_eq, β₂.natCard_blockIndex_eq, hK, natCard_hermitianTraceZero hK]

/-- For every `q ≥ 2`, the basic scheme's sequential attack cost `q² + q` is strictly smaller than
the joint nonce space size `q³` (`paper.md` L119 vs L206). -/
theorem basicScheme_attack_lt_joint_space {q : ℕ} (hq : 2 ≤ q) :
    q ^ 2 + q < q ^ 3 := by
  have h1 : q * q + q < q * q * q := by nlinarith
  simpa [pow_two, pow_succ] using h1

end BasicSchemeSequentialAttack

end Papers.arxiv_2504_10747
