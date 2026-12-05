module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Parvathi, A. Tamilselvi, D. Hepsi,
   "Study of $p$-Young tableaux, Robinson-Schensted correspondence and the lacunary Cauchy
   identity of group algebras $KG_{r}$ and $KSG_{r}$", arXiv:2507.00580,
   https://arxiv.org/abs/2507.00580. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_00580/README.md.
-/

public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.Data.Nat.Totient
public import Mathlib.RingTheory.ZMod.UnitsCyclic
public import TauCeti.GroupTheory.SpecificGroups.Affine.Basic

/-!
# Groups $G_r$ and $SG_r$, Hook Young Diagrams, and Block Operations

This module formalizes the group-theoretic and diagram-theoretic foundations of Section 2 of
M. Parvathi, A. Tamilselvi, and D. Hepsi, *Study of $p$-Young tableaux, Robinson-Schensted
correspondence and the lacunary Cauchy identity of group algebras $KG_r$ and $KSG_r$*
(`arXiv:2507.00580v1`):

- **Groups $G_r$ and $SG_r$**: realized on the canonical one-dimensional affine group
  `TauCeti.AffineGroup (ZMod (p ^ r))` ($\mathbb{Z}_{p^r} \rtimes \mathbb{Z}_{p^r}^*$), with
  translation generator $g$, unit generator $\tau$, involution $\tau^*$, subgroup
  $SG_r \le G_r$, element decompositions, cardinalities, and the semidirect-product isomorphism
  $SG_r \simeq* \mathbb{Z}_{p^{r-1}} \rtimes \mathbb{Z}_{p^r}^*$.
- **Hook Young diagrams $\lambda(k, i)$ and block operations $B_{m, n}$**: realized on Mathlib's
  `YoungDiagram`, with explicit cell membership, row/column lengths, injectivity, and block
  addition/removal operations.

## Main declarations

- `Papers.arxiv_2507_00580.GroupGr`, `Papers.arxiv_2507_00580.subgroupSGr`,
  `Papers.arxiv_2507_00580.GroupSGr`: the groups $G_r$ and $SG_r$.
- `Papers.arxiv_2507_00580.genG`, `Papers.arxiv_2507_00580.genTau`,
  `Papers.arxiv_2507_00580.tauStar`, `Papers.arxiv_2507_00580.exists_unitGenerator`:
  canonical generators and conjugation laws.
- `Papers.arxiv_2507_00580.groupSGrMulEquivSemidirect`: canonical isomorphism
  $SG_r \simeq* \mathbb{Z}_{p^{r-1}} \rtimes \mathbb{Z}_{p^r}^*$.
- `Papers.arxiv_2507_00580.hookDiagram`, `Papers.arxiv_2507_00580.HookBlock`,
  `Papers.arxiv_2507_00580.addHookBlock`, `Papers.arxiv_2507_00580.removeHookBlock`:
  hook Young diagrams $\lambda(k, i)$ and block addition/removal $B_{m, n}$.

## Source correspondence

- `Paper2rsl.tex`, lines 53–77 (Notation $\lambda(k, i)$): `hookDiagram`.
- `Paper2rsl.tex`, lines 80–85 (Groups $G_r$ and $SG_r$): `GroupGr`, `subgroupSGr`, `GroupSGr`,
  `genG`, `genTau`, `groupGr_eq_genTau_pow_mul_genG_pow`, `groupSGr_eq_genTau_pow_mul_genGp_pow`,
  `groupSGrMulEquivSemidirect`.
- `Paper2rsl.tex`, lines 106–156 (Remark 1, Definition 2.1, Example 2.2):
  `HookBlock`, `addHookBlock`, `removeHookBlock`, `example_addHookBlock_three_one`.
- `Paper2rsl.tex`, line 411 ($\tau^*$): `tauStar`, `tauStarSG`.
-/

public section

namespace Papers.arxiv_2507_00580

/-! ### Part 1: Groups $G_r$ and $SG_r$ -/

/-- The group $G_r = \mathbb{Z}_{p^r} \rtimes \mathbb{Z}_{p^r}^*$, realized as the canonical
one-dimensional affine group `TauCeti.AffineGroup (ZMod (p ^ r))`. -/
abbrev GroupGr (p r : ℕ) : Type :=
  TauCeti.AffineGroup (ZMod (p ^ r))

/-- Scoped finite-type structure on `GroupGr p r` when `NeZero p`. -/
noncomputable scoped instance instFintypeGroupGr (p r : ℕ) [NeZero p] : Fintype (GroupGr p r) := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero r (NeZero.ne p)⟩
  exact Fintype.ofEquiv (Multiplicative (ZMod (p ^ r)) × (ZMod (p ^ r))ˣ)
    SemidirectProduct.equivProd.symm

/-- Scoped decidable equality on `GroupGr p r`. -/
scoped instance instDecidableEqGroupGr (p r : ℕ) : DecidableEq (GroupGr p r) :=
  fun a b ↦ decidable_of_iff (a.left = b.left ∧ a.right = b.right)
    ⟨fun ⟨h1, h2⟩ ↦ SemidirectProduct.ext h1 h2, fun h ↦ ⟨congrArg _ h, congrArg _ h⟩⟩

/-- Euler totient order $\varphi(p^r) = p^{r - 1}(p - 1)$ of the unit subgroup for $r \ge 1$. -/
def unitOrder (p r : ℕ) : ℕ :=
  p ^ (r - 1) * (p - 1)

theorem unitOrder_def (p r : ℕ) : unitOrder p r = p ^ (r - 1) * (p - 1) := by rfl

/-- Totient identity $\varphi(p^r) = p^{r - 1}(p - 1)$ for $r \ge 1$. -/
theorem totient_prime_pow_eq_unitOrder {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) :
    Nat.totient (p ^ r) = unitOrder p r :=
  Nat.totient_prime_pow hp (by omega)

/-- Cardinality of $(\mathbb{Z}/p^r\mathbb{Z})^\times$ equals `unitOrder p r`. -/
theorem card_units_zmod_prime_pow {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) :
    Nat.card (ZMod (p ^ r))ˣ = unitOrder p r := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, totient_prime_pow_eq_unitOrder hp hr]

/-- For an odd prime $p$ and $r \ge 1$, the unit group $(\mathbb{Z}/p^r\mathbb{Z})^\times$ is
cyclic and admits a generator $t$ of order $p^{r - 1}(p - 1)$. -/
theorem exists_unitGenerator {p r : ℕ} (hp : p.Prime) (hodd : Odd p) (hr : 1 ≤ r) :
    ∃ t : (ZMod (p ^ r))ˣ, orderOf t = unitOrder p r := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    rcases hodd with ⟨k, hk⟩
    omega
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  have : IsCyclic (ZMod (p ^ r))ˣ := ZMod.isCyclic_units_of_prime_pow p hp hp2 r
  obtain ⟨t, ht⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod (p ^ r))ˣ)
  exact ⟨t, ht.trans (card_units_zmod_prime_pow hp hr)⟩

/-- Every unit in $(\mathbb{Z}/p^r\mathbb{Z})^\times$ is a power of a generator $t$ of order
`unitOrder p r`. -/
theorem mem_zpowers_of_orderOf_eq_unitOrder {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r)
    {t : (ZMod (p ^ r))ˣ} (ht : orderOf t = unitOrder p r) (u : (ZMod (p ^ r))ˣ) :
    u ∈ Subgroup.zpowers t := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  have hcard : Subgroup.zpowers t = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, ht, card_units_zmod_prime_pow hp hr]
  rw [hcard]
  trivial

/-- Canonical translation generator $g = (1, 1) \in G_r$ of order $p^r$. -/
def genG (p r : ℕ) : GroupGr p r :=
  SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod (p ^ r)))

/-- Canonical linear generator $\tau = (0, t^{-1}) \in G_r$ associated to a unit $t$, chosen so
that $\tau^{-1} g \tau = g^t$. -/
def genTau {p r : ℕ} (t : (ZMod (p ^ r))ˣ) : GroupGr p r :=
  SemidirectProduct.inr t⁻¹

/-- Half-turn power $\tau^* = \tau^{p^{r - 1}(p - 1) / 2}$ in $G_r$. -/
def tauStar {p r : ℕ} (t : (ZMod (p ^ r))ˣ) : GroupGr p r :=
  genTau t ^ (unitOrder p r / 2)

theorem tauStar_def {p r : ℕ} (t : (ZMod (p ^ r))ˣ) :
    tauStar t = genTau t ^ (unitOrder p r / 2) := by rfl

@[simp]
theorem left_genG (p r : ℕ) : (genG p r).left = Multiplicative.ofAdd (1 : ZMod (p ^ r)) := by rfl

@[simp]
theorem right_genG (p r : ℕ) : (genG p r).right = 1 := by rfl

@[simp]
theorem left_genTau {p r : ℕ} (t : (ZMod (p ^ r))ˣ) : (genTau t).left = 1 := by rfl

@[simp]
theorem right_genTau {p r : ℕ} (t : (ZMod (p ^ r))ˣ) : (genTau t).right = t⁻¹ := by rfl

@[simp]
theorem genG_pow (p r n : ℕ) :
    genG p r ^ n = SemidirectProduct.inl (Multiplicative.ofAdd (n : ZMod (p ^ r))) := by
  rw [genG, ← map_pow]
  congr 1
  ext
  simp

@[simp]
theorem genG_zpow (p r : ℕ) (z : ℤ) :
    genG p r ^ z = SemidirectProduct.inl (Multiplicative.ofAdd (z : ZMod (p ^ r))) := by
  rw [genG, ← map_zpow]
  congr 1
  ext
  simp

@[simp]
theorem genTau_pow {p r : ℕ} (t : (ZMod (p ^ r))ˣ) (n : ℕ) :
    genTau t ^ n = SemidirectProduct.inr (t⁻¹ ^ n) := by
  rw [genTau, ← map_pow]

@[simp]
theorem genTau_zpow {p r : ℕ} (t : (ZMod (p ^ r))ˣ) (z : ℤ) :
    genTau t ^ z = SemidirectProduct.inr (t⁻¹ ^ z) := by
  rw [genTau, ← map_zpow]

/-- Exact relation $g^{p^r} = 1$ in $G_r$. -/
theorem genG_pow_card (p r : ℕ) : genG p r ^ (p ^ r) = 1 := by
  rw [genG_pow]
  simp

/-- Exact relation $\tau^{p^{r - 1}(p - 1)} = 1$ in $G_r$. -/
theorem genTau_pow_unitOrder {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) (t : (ZMod (p ^ r))ˣ) :
    genTau t ^ unitOrder p r = 1 := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  rw [genTau_pow]
  have hcard : Fintype.card (ZMod (p ^ r))ˣ = unitOrder p r := by
    rw [← Nat.card_eq_fintype_card, card_units_zmod_prime_pow hp hr]
  rw [← hcard, pow_card_eq_one, map_one]

/-- Conjugation law $\tau^{-i} g^m \tau^i = g^{t^i m}$ in $G_r$. -/
theorem genTau_zpow_conj_genG_zpow {p r : ℕ} (t : (ZMod (p ^ r))ˣ) (i m : ℤ) :
    genTau t ^ (-i) * genG p r ^ m * genTau t ^ i =
      SemidirectProduct.inl
        (Multiplicative.ofAdd (((t ^ i : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) *
          (m : ZMod (p ^ r)))) := by
  rw [genTau_zpow, genG_zpow, genTau_zpow]
  have h1 : t⁻¹ ^ (-i) = t ^ i := by simp
  have h2 : t⁻¹ ^ i = (t ^ i)⁻¹ := by simp
  rw [h1, h2]
  ext
  · simp [SemidirectProduct.mul_left, TauCeti.affineAction_apply_toAdd, -map_zpow]
  · simp [SemidirectProduct.mul_right]

/-- Natural-exponent conjugation law $\tau^{-i} g^m \tau^i = g^{t^i m}$ in $G_r$. -/
theorem genTau_zpow_conj_genG_pow {p r : ℕ} (t : (ZMod (p ^ r))ˣ) (i : ℤ) (m : ℕ) :
    genTau t ^ (-i) * genG p r ^ m * genTau t ^ i =
      SemidirectProduct.inl
        (Multiplicative.ofAdd (((t ^ i : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) *
          (m : ZMod (p ^ r)))) := by
  simpa using genTau_zpow_conj_genG_zpow t i (m : ℤ)

/-- All powers of $\tau$ commute with $\tau^*$. -/
theorem commute_tauStar_genTau_zpow {p r : ℕ} (t : (ZMod (p ^ r))ˣ) (z : ℤ) :
    Commute (tauStar t) (genTau t ^ z) := by
  rw [tauStar]
  exact Commute.zpow_right (Commute.pow_left (Commute.refl (genTau t)) _) z

/-- For an odd prime $p$ and $r \ge 1$, $(\tau^*)^2 = 1$ in $G_r$. -/
theorem tauStar_sq {p r : ℕ} (hp : p.Prime) (hodd : Odd p) (hr : 1 ≤ r) (t : (ZMod (p ^ r))ˣ) :
    tauStar t ^ 2 = 1 := by
  rw [tauStar, ← pow_mul]
  have heven : 2 ∣ unitOrder p r := by
    rcases hodd with ⟨k, hk⟩
    refine ⟨p ^ (r - 1) * k, ?_⟩
    rw [unitOrder_def, hk]
    have hsub : 2 * k + 1 - 1 = 2 * k := by omega
    rw [hsub]
    ring
  rw [Nat.div_mul_cancel heven]
  exact genTau_pow_unitOrder hp hr t

/-- Cardinality of $G_r$: $|G_r| = p^r \cdot p^{r - 1}(p - 1)$. -/
theorem card_groupGr {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) :
    Nat.card (GroupGr p r) = p ^ r * unitOrder p r := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod]
  have h1 : Nat.card (Multiplicative (ZMod (p ^ r))) = p ^ r := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  rw [h1, card_units_zmod_prime_pow hp hr]

/-- Every element of $G_r$ can be written in the form $\tau^i g^j$ with
$1 \le i \le p^{r - 1}(p - 1)$ and $1 \le j \le p^r$. -/
theorem groupGr_eq_genTau_pow_mul_genG_pow {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r)
    {t : (ZMod (p ^ r))ˣ} (ht : orderOf t = unitOrder p r) (x : GroupGr p r) :
    ∃ i j : ℕ, 1 ≤ i ∧ i ≤ unitOrder p r ∧ 1 ≤ j ∧ j ≤ p ^ r ∧
      x = genTau t ^ i * genG p r ^ j := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  have hu : x.right⁻¹ ∈ Subgroup.zpowers t :=
    mem_zpowers_of_orderOf_eq_unitOrder hp hr ht x.right⁻¹
  rcases Subgroup.mem_zpowers_iff.mp hu with ⟨k, hk⟩
  have hord_pos : 0 < unitOrder p r := by
    rw [unitOrder_def]
    exact Nat.mul_pos (pow_pos hp.pos _) (Nat.sub_pos_of_lt hp.one_lt)
  let i0 : ℕ := (k % (unitOrder p r : ℤ)).toNat
  let i : ℕ := if i0 = 0 then unitOrder p r else i0
  have hi_bounds : 1 ≤ i ∧ i ≤ unitOrder p r := by
    have hmod_nonneg : 0 ≤ k % (unitOrder p r : ℤ) :=
      Int.emod_nonneg k (by exact_mod_cast hord_pos.ne')
    have hmod_lt : k % (unitOrder p r : ℤ) < unitOrder p r :=
      Int.emod_lt_of_pos k (by exact_mod_cast hord_pos)
    have hi0_lt : i0 < unitOrder p r := by omega
    dsimp [i]
    split_ifs <;> omega
  have hti : t⁻¹ ^ i = x.right := by
    have hti0 : t ^ (i : ℤ) = t ^ k := by
      have hmod : (i : ℤ) ≡ k [ZMOD (unitOrder p r : ℤ)] := by
        dsimp [i, i0]
        have hmod_nonneg : 0 ≤ k % (unitOrder p r : ℤ) :=
          Int.emod_nonneg k (by exact_mod_cast hord_pos.ne')
        split_ifs with h0
        · have hk0 : k % (unitOrder p r : ℤ) = 0 := by omega
          rw [Int.ModEq, Int.emod_self, hk0]
        · rw [Int.toNat_of_nonneg hmod_nonneg]
          exact Int.mod_modEq k (unitOrder p r)
      rw [← ht] at hmod
      rcases Int.modEq_iff_dvd.mp hmod.symm with ⟨q, hq⟩
      have hi_eq : (i : ℤ) = k + (orderOf t : ℤ) * q := by linarith
      rw [hi_eq, zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, mul_one]
    calc
      t⁻¹ ^ i = (t ^ (i : ℤ))⁻¹ := by simp
      _ = (t ^ k)⁻¹ := by rw [hti0]
      _ = (x.right⁻¹)⁻¹ := by rw [hk]
      _ = x.right := inv_inv x.right
  let a : ZMod (p ^ r) := ((x.right⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) * x.left.toAdd
  let j : ℕ := if a.val = 0 then p ^ r else a.val
  have hj_bounds : 1 ≤ j ∧ j ≤ p ^ r := by
    have hlt : a.val < p ^ r := a.val_lt
    have hpos : 0 < p ^ r := pow_pos hp.pos r
    dsimp [j]
    split_ifs <;> omega
  have hja : (j : ZMod (p ^ r)) = a := by
    dsimp [j]
    split_ifs with ha0
    · have ha_zero : a = 0 := (ZMod.val_eq_zero a).mp ha0
      simp [ha_zero]
    · exact ZMod.natCast_zmod_val a
  refine ⟨i, j, hi_bounds.1, hi_bounds.2, hj_bounds.1, hj_bounds.2, ?_⟩
  rw [genTau_pow, genG_pow, hti, hja]
  ext
  · simp [SemidirectProduct.mul_left, a, ← mul_assoc]
  · simp [SemidirectProduct.mul_right]

private theorem left_toAdd_mul {p r : ℕ} (x y : GroupGr p r) :
    (x * y).left.toAdd = x.left.toAdd + (x.right : ZMod (p ^ r)) * y.left.toAdd := by
  rw [SemidirectProduct.mul_left, toAdd_mul, TauCeti.affineAction_apply_toAdd]

private theorem mul_mod_div_prime_pow {p r M : ℕ} (hp : 0 < p) (hr : 1 ≤ r) :
    (p * M) % (p ^ r) / p = M % (p ^ (r - 1)) := by
  have hpow : p ^ r = p * p ^ (r - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ']
  rw [hpow, Nat.mul_mod_mul_left, Nat.mul_div_right _ hp]

/-- The subgroup $SG_r \le G_r$ consisting of elements whose translation coordinate is a
multiple of $p$ in $\mathbb{Z}/p^r\mathbb{Z}$. -/
def subgroupSGr (p r : ℕ) : Subgroup (GroupGr p r) where
  carrier := {x | x.left.toAdd ∈ Ideal.span {(p : ZMod (p ^ r))}}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [left_toAdd_mul]
    exact Ideal.add_mem _ hx (Ideal.mul_mem_left _ _ hy)
  inv_mem' {x} hx := by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    have hmul : (x⁻¹ * x).left.toAdd = 0 := by simp
    rw [left_toAdd_mul, SemidirectProduct.inv_right] at hmul
    have hinv : (x⁻¹).left.toAdd =
        -(((x.right⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) * x.left.toAdd) :=
      eq_neg_of_add_eq_zero_left hmul
    rw [hinv]
    exact Submodule.neg_mem _ (Ideal.mul_mem_left _ _ hx)

/-- Type alias for the subgroup $SG_r$. -/
abbrev GroupSGr (p r : ℕ) : Type :=
  subgroupSGr p r

@[simp]
theorem mem_subgroupSGr_iff {p r : ℕ} (x : GroupGr p r) :
    x ∈ subgroupSGr p r ↔ ∃ c : ZMod (p ^ r), (p : ZMod (p ^ r)) * c = x.left.toAdd := by
  change x.left.toAdd ∈ Ideal.span {(p : ZMod (p ^ r))} ↔ _
  rw [Ideal.mem_span_singleton]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩, fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩⟩

/-- Decidable membership in `subgroupSGr p r` when `NeZero p`. -/
noncomputable instance instDecidablePredSubgroupSGr (p r : ℕ) [NeZero p] :
    DecidablePred (· ∈ subgroupSGr p r) := fun x ↦ by
  have : NeZero (p ^ r) := ⟨pow_ne_zero r (NeZero.ne p)⟩
  exact decidable_of_iff (∃ c : ZMod (p ^ r), (p : ZMod (p ^ r)) * c = x.left.toAdd)
    (mem_subgroupSGr_iff x).symm

/-- Fintype structure on `GroupSGr p r` when `NeZero p`. -/
noncomputable instance instFintypeGroupSGr (p r : ℕ) [NeZero p] : Fintype (GroupSGr p r) :=
  Subtype.fintype (· ∈ subgroupSGr p r)

/-- Translation generator $g^p \in SG_r$ of order $p^{r - 1}$. -/
def genGp (p r : ℕ) : GroupSGr p r :=
  ⟨genG p r ^ p, by
    rw [mem_subgroupSGr_iff]
    exact ⟨1, by simp⟩⟩

/-- Linear generator $\tau \in SG_r$. -/
def genTauSG {p r : ℕ} (t : (ZMod (p ^ r))ˣ) : GroupSGr p r :=
  ⟨genTau t, by
    rw [mem_subgroupSGr_iff]
    exact ⟨0, by simp⟩⟩

/-- Half-turn element $\tau^* \in SG_r$. -/
def tauStarSG {p r : ℕ} (t : (ZMod (p ^ r))ˣ) : GroupSGr p r :=
  genTauSG t ^ (unitOrder p r / 2)

@[simp]
theorem coe_genGp (p r : ℕ) : (genGp p r : GroupGr p r) = genG p r ^ p := by rfl

@[simp]
theorem coe_genTauSG {p r : ℕ} (t : (ZMod (p ^ r))ˣ) :
    (genTauSG t : GroupGr p r) = genTau t := by rfl

@[simp]
theorem coe_tauStarSG {p r : ℕ} (t : (ZMod (p ^ r))ˣ) :
    (tauStarSG t : GroupGr p r) = tauStar t := by rfl

/-- Action of $(\mathbb{Z}/p^r\mathbb{Z})^\times$ on $\mathbb{Z}/p^{r - 1}\mathbb{Z}$ via the
canonical ring projection $\mathbb{Z}/p^r\mathbb{Z} \to \mathbb{Z}/p^{r - 1}\mathbb{Z}$. -/
def sgUnitAction (p r : ℕ) :
    (ZMod (p ^ r))ˣ →* MulAut (Multiplicative (ZMod (p ^ (r - 1)))) :=
  (TauCeti.affineAction (ZMod (p ^ (r - 1)))).comp
    (Units.map (ZMod.castHom (pow_dvd_pow p (Nat.sub_le r 1)) (ZMod (p ^ (r - 1)))).toMonoidHom)

@[simp]
theorem sgUnitAction_apply_toAdd {p r : ℕ} (u : (ZMod (p ^ r))ˣ)
    (z : Multiplicative (ZMod (p ^ (r - 1)))) :
    (sgUnitAction p r u z).toAdd =
      ZMod.castHom (pow_dvd_pow p (Nat.sub_le r 1)) (ZMod (p ^ (r - 1))) (u : ZMod (p ^ r)) *
        z.toAdd := by
  simp [sgUnitAction]

/-- Canonical group isomorphism $SG_r \simeq* \mathbb{Z}_{p^{r - 1}} \rtimes \mathbb{Z}_{p^r}^*$
for $r \ge 1$. -/
def groupSGrMulEquivSemidirect {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) :
    GroupSGr p r ≃* (Multiplicative (ZMod (p ^ (r - 1))) ⋊[sgUnitAction p r] (ZMod (p ^ r))ˣ) where
  toFun x :=
    ⟨Multiplicative.ofAdd ((x.1.left.toAdd.val / p : ℕ) : ZMod (p ^ (r - 1))), x.1.right⟩
  invFun y :=
    ⟨⟨Multiplicative.ofAdd ((p * y.left.toAdd.val : ℕ) : ZMod (p ^ r)), y.right⟩, by
      rw [mem_subgroupSGr_iff]
      refine ⟨(y.left.toAdd.val : ZMod (p ^ r)), ?_⟩
      push_cast
      rfl⟩
  left_inv x := by
    have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
    have : NeZero (p ^ (r - 1)) := ⟨pow_ne_zero (r - 1) hp.ne_zero⟩
    have hpow : p * p ^ (r - 1) = p ^ r := by
      conv_rhs => rw [← Nat.sub_add_cancel hr, pow_succ']
    have hdvd_pow : p ∣ p ^ r := dvd_pow_self p (by omega)
    rcases (mem_subgroupSGr_iff x.1).mp x.2 with ⟨c, hc⟩
    have hdvd : p ∣ x.1.left.toAdd.val := by
      have hval : x.1.left.toAdd.val = (p * c.val) % (p ^ r) := by
        rw [← hc]
        simp [ZMod.val_mul]
      rw [hval]
      exact (Nat.dvd_mod_iff hdvd_pow).mpr (dvd_mul_right p _)
    have hlt : x.1.left.toAdd.val / p < p ^ (r - 1) := by
      apply Nat.div_lt_of_lt_mul
      rw [hpow]
      exact x.1.left.toAdd.val_lt
    ext
    · change ((p * (((x.1.left.toAdd.val / p : ℕ) : ZMod (p ^ (r - 1))).val) : ℕ) :
        ZMod (p ^ r)) = x.1.left.toAdd
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_div_cancel' hdvd, ZMod.natCast_zmod_val]
    · rfl
  right_inv y := by
    have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
    have : NeZero (p ^ (r - 1)) := ⟨pow_ne_zero (r - 1) hp.ne_zero⟩
    have hpow : p * p ^ (r - 1) = p ^ r := by
      conv_rhs => rw [← Nat.sub_add_cancel hr, pow_succ']
    have hlt : p * y.left.toAdd.val < p ^ r :=
      calc
        p * y.left.toAdd.val < p * p ^ (r - 1) :=
          Nat.mul_lt_mul_of_pos_left y.left.toAdd.val_lt hp.pos
        _ = p ^ r := hpow
    ext
    · change ((((p * y.left.toAdd.val : ℕ) : ZMod (p ^ r)).val / p : ℕ) : ZMod (p ^ (r - 1))) =
        y.left.toAdd
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_div_right _ hp.pos, ZMod.natCast_zmod_val]
    · rfl
  map_mul' x y := by
    have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
    have : NeZero (p ^ (r - 1)) := ⟨pow_ne_zero (r - 1) hp.ne_zero⟩
    have hdvd_pow : p ∣ p ^ r := dvd_pow_self p (by omega)
    have hx_dvd : p ∣ x.1.left.toAdd.val := by
      rcases (mem_subgroupSGr_iff x.1).mp x.2 with ⟨c, hc⟩
      have hval : x.1.left.toAdd.val = (p * c.val) % (p ^ r) := by
        rw [← hc]; simp [ZMod.val_mul]
      rw [hval]
      exact (Nat.dvd_mod_iff hdvd_pow).mpr (dvd_mul_right p _)
    have hy_dvd : p ∣ y.1.left.toAdd.val := by
      rcases (mem_subgroupSGr_iff y.1).mp y.2 with ⟨c, hc⟩
      have hval : y.1.left.toAdd.val = (p * c.val) % (p ^ r) := by
        rw [← hc]; simp [ZMod.val_mul]
      rw [hval]
      exact (Nat.dvd_mod_iff hdvd_pow).mpr (dvd_mul_right p _)
    ext
    · rw [SemidirectProduct.mul_left, toAdd_mul, sgUnitAction_apply_toAdd, toAdd_ofAdd,
        toAdd_ofAdd, toAdd_ofAdd]
      have hxy : ((x * y).1.left.toAdd).val =
          (x.1.left.toAdd.val + (x.1.right : ZMod (p ^ r)).val * y.1.left.toAdd.val) %
            (p ^ r) := by
        rw [Subgroup.coe_mul, left_toAdd_mul, ZMod.val_add, ZMod.val_mul]
        simp [Nat.add_mod_mod]
      rcases hx_dvd with ⟨ax, hax⟩
      rcases hy_dvd with ⟨ay, hay⟩
      have hdiv_lhs : ((x * y).1.left.toAdd).val / p =
          (ax + (x.1.right : ZMod (p ^ r)).val * ay) % (p ^ (r - 1)) := by
        rw [hxy, hax, hay]
        have hpull : p * ax + (x.1.right : ZMod (p ^ r)).val * (p * ay) =
            p * (ax + (x.1.right : ZMod (p ^ r)).val * ay) := by ring
        rw [hpull]
        exact mul_mod_div_prime_pow hp.pos hr
      rw [hdiv_lhs, hax, hay, Nat.mul_div_right _ hp.pos, Nat.mul_div_right _ hp.pos]
      have hcast : ZMod.castHom (pow_dvd_pow p (Nat.sub_le r 1)) (ZMod (p ^ (r - 1)))
          (x.1.right : ZMod (p ^ r)) =
          ((x.1.right : ZMod (p ^ r)).val : ZMod (p ^ (r - 1))) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val (x.1.right : ZMod (p ^ r))]
        exact map_natCast _ _
      rw [hcast, ZMod.natCast_mod]
      push_cast
      ring
    · rfl

/-- Cardinality of $SG_r$: $|SG_r| = p^{r - 1} \cdot p^{r - 1}(p - 1)$. -/
theorem card_groupSGr {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) :
    Nat.card (GroupSGr p r) = p ^ (r - 1) * unitOrder p r := by
  have : NeZero (p ^ (r - 1)) := ⟨pow_ne_zero (r - 1) hp.ne_zero⟩
  rw [Nat.card_congr (groupSGrMulEquivSemidirect hp hr).toEquiv,
    Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod]
  have h1 : Nat.card (Multiplicative (ZMod (p ^ (r - 1)))) = p ^ (r - 1) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  rw [h1, card_units_zmod_prime_pow hp hr]

/-- Every element of $SG_r$ can be written in the form $\tau^i (g^p)^j$ with
$1 \le i \le p^{r - 1}(p - 1)$ and $1 \le j \le p^{r - 1}$. -/
theorem groupSGr_eq_genTau_pow_mul_genGp_pow {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r)
    {t : (ZMod (p ^ r))ˣ} (ht : orderOf t = unitOrder p r) (x : GroupSGr p r) :
    ∃ i j : ℕ, 1 ≤ i ∧ i ≤ unitOrder p r ∧ 1 ≤ j ∧ j ≤ p ^ (r - 1) ∧
      x = genTauSG t ^ i * genGp p r ^ j := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  have hpow : p * p ^ (r - 1) = p ^ r := by
    conv_rhs => rw [← Nat.sub_add_cancel hr, pow_succ']
  have hdvd_pow : p ∣ p ^ r := dvd_pow_self p (by omega)
  obtain ⟨i, m, hi1, hi2, hm1, hm2, hxm⟩ := groupGr_eq_genTau_pow_mul_genG_pow hp hr ht x.1
  have hm_mem : genG p r ^ m ∈ subgroupSGr p r := by
    have hx_eq : genG p r ^ m = (genTau t ^ i)⁻¹ * x.1 := eq_inv_mul_of_mul_eq hxm.symm
    rw [hx_eq]
    exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.pow_mem _ (genTauSG t).2 i)) x.2
  rcases (mem_subgroupSGr_iff _).mp hm_mem with ⟨c, hc⟩
  have hdvd : p ∣ m := by
    have hleft : (genG p r ^ m).left.toAdd = (m : ZMod (p ^ r)) := by
      rw [genG_pow]; rfl
    have hval : (m : ZMod (p ^ r)).val = (p * c.val) % (p ^ r) := by
      rw [← hleft, ← hc]
      simp [ZMod.val_mul]
    have hmod_dvd : p ∣ m % (p ^ r) := by
      rw [← ZMod.val_natCast, hval]
      exact (Nat.dvd_mod_iff hdvd_pow).mpr (dvd_mul_right p _)
    exact (Nat.dvd_mod_iff hdvd_pow).mp hmod_dvd
  rcases hdvd with ⟨j, rfl⟩
  refine ⟨i, j, hi1, hi2, ?_, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp at hm1
    · exact hj
  · rw [← hpow] at hm2
    exact le_of_mul_le_mul_left hm2 hp.pos
  · apply Subtype.ext
    simpa [pow_mul] using hxm

/-! ### Part 2: Hook Young Diagrams $\lambda(k, i)$ and Block Operations $B_{m, n}$ -/

/-- The hook Young diagram $\lambda(k, i) = [k - i, 1^i]$ on Mathlib's `YoungDiagram`: when
$i < k$, row $0$ has length $k - i$ and rows $1, \dots, i$ have length $1$ (when $k = 0$ it is
$\bot$, and when $k \le i$ with $k > 0$ it defaults to the single-column diagram $[1^k]$). -/
def hookDiagram (k i : ℕ) : YoungDiagram where
  cells :=
    if k = 0 then ∅
    else if i < k then
      ({0} ×ˢ Finset.range (k - i)) ∪ (Finset.range (i + 1) ×ˢ {0})
    else
      Finset.range k ×ˢ {0}
  isLowerSet := by
    intro a b hab ha
    have ⟨hb1, hb2⟩ := Prod.le_def.mp hab
    simp only [Finset.mem_coe] at ha ⊢
    split_ifs at ha ⊢ with hk hik
    · simp at ha
    · simp only [Finset.mem_union, Finset.mem_product, Finset.mem_singleton, Finset.mem_range]
        at ha ⊢
      rcases ha with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩
      · left; exact ⟨by omega, by omega⟩
      · right; exact ⟨by omega, by omega⟩
    · simp only [Finset.mem_product, Finset.mem_range, Finset.mem_singleton] at ha ⊢
      exact ⟨by omega, by omega⟩

@[simp]
theorem hookDiagram_zero (i : ℕ) : hookDiagram 0 i = ⊥ := by
  ext c
  simp [hookDiagram]

theorem mem_hookDiagram_iff {k i r c : ℕ} (hi : i < k) :
    (r, c) ∈ hookDiagram k i ↔ (r = 0 ∧ c < k - i) ∨ (r ≤ i ∧ c = 0) := by
  have hk : k ≠ 0 := by omega
  change (r, c) ∈ (hookDiagram k i).cells ↔ _
  dsimp [hookDiagram]
  split_ifs with h0
  · exact False.elim (hk h0)
  · simp only [Finset.mem_union, Finset.mem_product, Finset.mem_singleton, Finset.mem_range]
    omega

@[simp]
theorem card_hookDiagram (k i : ℕ) : (hookDiagram k i).card = k := by
  change (hookDiagram k i).cells.card = k
  dsimp [hookDiagram]
  split_ifs with hk hik
  · simp [hk]
  · have hinter : (({0} ×ˢ Finset.range (k - i)) ∩ (Finset.range (i + 1) ×ˢ {0}) :
        Finset (ℕ × ℕ)) = {(0, 0)} := by
      ext ⟨r, c⟩
      simp only [Finset.mem_inter, Finset.mem_product, Finset.mem_singleton, Finset.mem_range,
        Prod.mk.injEq]
      omega
    rw [Finset.card_union, hinter]
    simp
    omega
  · simp

@[simp]
theorem rowLen_hookDiagram_zero {k i : ℕ} (hi : i < k) :
    (hookDiagram k i).rowLen 0 = k - i := by
  apply le_antisymm
  · rw [← not_lt, ← YoungDiagram.mem_iff_lt_rowLen, mem_hookDiagram_iff hi]
    omega
  · have hm : (0, k - i - 1) ∈ hookDiagram k i := by
      rw [mem_hookDiagram_iff hi]
      left
      omega
    rw [YoungDiagram.mem_iff_lt_rowLen] at hm
    omega

@[simp]
theorem rowLen_hookDiagram_of_pos {k i r : ℕ} (hi : i < k) (hr : 1 ≤ r) :
    (hookDiagram k i).rowLen r = if r ≤ i then 1 else 0 := by
  split_ifs with hri
  · apply le_antisymm
    · rw [← not_lt, ← YoungDiagram.mem_iff_lt_rowLen, mem_hookDiagram_iff hi]
      omega
    · have hm : (r, 0) ∈ hookDiagram k i := by
        rw [mem_hookDiagram_iff hi]
        exact Or.inr ⟨hri, rfl⟩
      rw [YoungDiagram.mem_iff_lt_rowLen] at hm
      omega
  · by_contra hne
    have hm : (r, 0) ∈ hookDiagram k i :=
      YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)
    rw [mem_hookDiagram_iff hi] at hm
    omega

@[simp]
theorem colLen_hookDiagram_zero {k i : ℕ} (hi : i < k) :
    (hookDiagram k i).colLen 0 = i + 1 := by
  apply le_antisymm
  · rw [← not_lt, ← YoungDiagram.mem_iff_lt_colLen, mem_hookDiagram_iff hi]
    omega
  · have hm : (i, 0) ∈ hookDiagram k i := by
      rw [mem_hookDiagram_iff hi]
      exact Or.inr ⟨le_rfl, rfl⟩
    rw [YoungDiagram.mem_iff_lt_colLen] at hm
    omega

/-- Two valid hook partitions $\lambda(k_1, i_1)$ and $\lambda(k_2, i_2)$ ($i_1 < k_1$,
$i_2 < k_2$) yield equal `YoungDiagram`s if and only if $k_1 = k_2$ and $i_1 = i_2$. -/
theorem hookDiagram_eq_iff {k₁ i₁ k₂ i₂ : ℕ} (h₁ : i₁ < k₁) (h₂ : i₂ < k₂) :
    hookDiagram k₁ i₁ = hookDiagram k₂ i₂ ↔ k₁ = k₂ ∧ i₁ = i₂ := by
  constructor
  · intro h
    have hk : k₁ = k₂ := by
      have := congrArg YoungDiagram.card h
      simpa using this
    subst hk
    have hi : i₁ + 1 = i₂ + 1 := by
      have := congrArg (fun μ : YoungDiagram ↦ μ.colLen 0) h
      simpa [colLen_hookDiagram_zero h₁, colLen_hookDiagram_zero h₂] using this
    exact ⟨rfl, by omega⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- A hook block $B_{m, n}$ adding $m$ horizontal boxes to the first row and $n$ vertical boxes
to the first column. -/
@[ext]
structure HookBlock where
  /-- Number of horizontal boxes $m$ added to or removed from the first row. -/
  horiz : ℕ
  /-- Number of vertical boxes $n$ added to or removed from the first column. -/
  vert : ℕ
  deriving DecidableEq, Repr

/-- Total number of boxes $m + n$ in the hook block $B_{m, n}$. -/
def HookBlock.size (B : HookBlock) : ℕ :=
  B.horiz + B.vert

@[simp]
theorem HookBlock.size_mk (m n : ℕ) : (HookBlock.mk m n).size = m + n := by rfl

/-- Adding a block $B_{m, n}$ to a `YoungDiagram` $\mu$ by appending $m$ boxes at the end of row
$0$ and $n$ boxes at the end of column $0$ (Definition 2.1). -/
def addHookBlock (μ : YoungDiagram) (B : HookBlock) : YoungDiagram where
  cells :=
    if μ.cells = ∅ then
      if B.size = 0 then ∅
      else ({0} ×ˢ Finset.range B.horiz) ∪ (Finset.range B.vert ×ˢ {0})
    else
      μ.cells ∪ ({0} ×ˢ Finset.range (μ.rowLen 0 + B.horiz)) ∪
        (Finset.range (μ.colLen 0 + B.vert) ×ˢ {0})
  isLowerSet := by
    intro a b hab ha
    have ⟨hb1, hb2⟩ := Prod.le_def.mp hab
    simp only [Finset.mem_coe] at ha ⊢
    split_ifs at ha ⊢ with hbot hsize
    · simp at ha
    · simp only [Finset.mem_union, Finset.mem_product, Finset.mem_singleton, Finset.mem_range]
        at ha ⊢
      rcases ha with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩
      · left; exact ⟨by omega, by omega⟩
      · right; exact ⟨by omega, by omega⟩
    · simp only [Finset.mem_union, Finset.mem_product, Finset.mem_singleton, Finset.mem_range]
        at ha ⊢
      rcases ha with (ha | ⟨ha1, ha2⟩) | ⟨ha1, ha2⟩
      · left; left; exact μ.isLowerSet hab ha
      · left; right; exact ⟨by omega, by omega⟩
      · right; exact ⟨by omega, by omega⟩

/-- Removing a block $B_{m, n}$ from a `YoungDiagram` $\mu$ by truncating the last $m$ boxes of
row $0$ and the last $n$ boxes of column $0$ (Definition 2.1). -/
def removeHookBlock (μ : YoungDiagram) (B : HookBlock) : YoungDiagram where
  cells := μ.cells ∩ (Finset.range (μ.colLen 0 - B.vert) ×ˢ Finset.range (μ.rowLen 0 - B.horiz))
  isLowerSet := by
    intro a b hab ha
    have ⟨hb1, hb2⟩ := Prod.le_def.mp hab
    simp only [Finset.mem_coe, Finset.mem_inter, Finset.mem_product, Finset.mem_range] at ha ⊢
    exact ⟨μ.isLowerSet hab ha.1, by omega, by omega⟩

/-- Adding block $B_{m, n}$ to the hook diagram $\lambda(k, i)$ ($i < k$) produces
$\lambda(k + m + n, i + n)$. -/
@[simp]
theorem addHookBlock_hookDiagram {k i : ℕ} (hi : i < k) (B : HookBlock) :
    addHookBlock (hookDiagram k i) B = hookDiagram (k + B.horiz + B.vert) (i + B.vert) := by
  have hne : (hookDiagram k i).cells ≠ ∅ := by
    intro h
    have hcard : (hookDiagram k i).card = 0 := by
      change (hookDiagram k i).cells.card = 0
      simp [h]
    rw [card_hookDiagram] at hcard
    omega
  have hcells : (addHookBlock (hookDiagram k i) B).cells =
      (hookDiagram k i).cells ∪ ({0} ×ˢ Finset.range ((hookDiagram k i).rowLen 0 + B.horiz)) ∪
        (Finset.range ((hookDiagram k i).colLen 0 + B.vert) ×ˢ {0}) := by
    rw [addHookBlock]
    simp [hne]
  ext ⟨r, c⟩
  change (r, c) ∈ (addHookBlock (hookDiagram k i) B).cells ↔
    (r, c) ∈ hookDiagram (k + B.horiz + B.vert) (i + B.vert)
  rw [hcells, mem_hookDiagram_iff (by omega)]
  simp only [Finset.mem_union, YoungDiagram.mem_cells, mem_hookDiagram_iff hi,
    Finset.mem_product, Finset.mem_singleton, Finset.mem_range,
    rowLen_hookDiagram_zero hi, colLen_hookDiagram_zero hi]
  omega

/-- Removing block $B_{m, n}$ from $\lambda(k + m + n, i + n)$ ($i < k$) recovers
$\lambda(k, i)$. -/
@[simp]
theorem removeHookBlock_hookDiagram {k i : ℕ} (hi : i < k) (B : HookBlock) :
    removeHookBlock (hookDiagram (k + B.horiz + B.vert) (i + B.vert)) B = hookDiagram k i := by
  have hi' : i + B.vert < k + B.horiz + B.vert := by omega
  ext ⟨r, c⟩
  change (r, c) ∈ (removeHookBlock (hookDiagram (k + B.horiz + B.vert) (i + B.vert)) B).cells ↔
    (r, c) ∈ hookDiagram k i
  rw [removeHookBlock]
  simp only [Finset.mem_inter, YoungDiagram.mem_cells, mem_hookDiagram_iff hi',
    mem_hookDiagram_iff hi, Finset.mem_product, Finset.mem_range,
    colLen_hookDiagram_zero hi', rowLen_hookDiagram_zero hi']
  omega

/-- Concrete verification of Example 2.2 (`Paper2rsl.tex`, lines 136–156): adding $B_{2 - t, t}$
($0 \le t \le 2$) to the 3-box diagram $\lambda(3, 1)$ yields $\lambda(5, 1 + t)$. -/
theorem example_addHookBlock_three_one (t : ℕ) (ht : t ≤ 2) :
    addHookBlock (hookDiagram 3 1) ⟨2 - t, t⟩ = hookDiagram 5 (1 + t) := by
  rw [addHookBlock_hookDiagram (by omega)]
  dsimp
  congr 1
  omega

/-- Concrete verification of the Example 2.2 label discrepancy (`Paper2rsl.tex`, line 137):
$\lambda(2, 1)$ has only $2$ boxes (not $3$), and adding $B_{2 - t, t}$ yields $4$-box diagrams
rather than $\lambda(5, 1 + t) \in W^2_1$. -/
theorem example_2_2_printed_hookDiagram_two_one_ne (t : ℕ) (ht : t ≤ 2) :
    (hookDiagram 2 1).card ≠ 3 ∧
      addHookBlock (hookDiagram 2 1) ⟨2 - t, t⟩ ≠ hookDiagram 5 (1 + t) := by
  refine ⟨by decide, fun h ↦ ?_⟩
  have hc := congrArg YoungDiagram.card h
  rw [addHookBlock_hookDiagram (by omega), card_hookDiagram, card_hookDiagram] at hc
  dsimp at hc
  omega

end Papers.arxiv_2507_00580
