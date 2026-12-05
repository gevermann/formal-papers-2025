module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malcolm Hoong Wai Chen, "Rings as unions of
   proper ideals", arXiv:2508.05455 (v2), https://arxiv.org/abs/2508.05455. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.NonUnitalSubring.Covering
public import Papers.arxiv_2508_05455.Defs

import PaperLib.GroupTheory.PGroup.CoveringNumber

/-!
# Ideal Covering Numbers of Order-$p^2$ Rings, Four Infinite Ring Families, and Matrix Subrings

This module establishes in Lean with standard axioms the chain of covering-number inequalities for
associative non-unital rings, the subgroup and ideal-cover characterization for rings of order $p^2$
with elementary abelian additive group $C_p \times C_p$, the exact left, right, and two-sided ideal
covering numbers of the four infinite prime-indexed families $R_1(p), R_2(p), R_3(p), R_4(p)$, and
the covering numbers of the four-element matrix subrings $X \le \mathcal{M}_2(\mathbb{Z}_4)$ and
$Y, Z \le \mathcal{M}_2(\mathbb{Z}_2)$ studied by Malcolm Hoong Wai Chen in *Rings as unions of
proper ideals* (`arXiv:2508.05455v2`).

## Main declarations

- `Papers.«arxiv-2508.05455».coveringNumber_chain_inequalities`: the fundamental chain of
  inequalities $\sigma(R^+) \le \sigma(R) \le \eta_\ell(R), \eta_r(R) \le \eta(R)$ for every
  associative non-unital ring $R$.
- `Papers.«arxiv-2508.05455».orderPSquareSubgroup`,
  `Papers.«arxiv-2508.05455».orderPSquareSubgroup_zero`,
  `Papers.«arxiv-2508.05455».orderPSquareSubgroup_castSucc`,
  `Papers.«arxiv-2508.05455».orderPSquareSubgroup_last`,
  `Papers.«arxiv-2508.05455».orderPSquareSubgroup_ne_bot`,
  `Papers.«arxiv-2508.05455».orderPSquareSubgroup_ne_top`,
  `Papers.«arxiv-2508.05455».nonempty_orderPSquareSubgroup_addEquiv_zmod`,
  `Papers.«arxiv-2508.05455».orderPSquareSubgroup_injective`,
  `Papers.«arxiv-2508.05455».orderPSquareSubgroup_inf_eq_bot`,
  `Papers.«arxiv-2508.05455».iUnion_orderPSquareSubgroup`,
  `Papers.«arxiv-2508.05455».existsUnique_orderPSquareSubgroup_of_ne_bot_of_ne_top`: the $p + 1$
  cyclic subgroups $I_0 = \langle a \rangle$, $I_j = \langle a + jb \rangle$ ($1 \le j \le p - 1$),
  and $I_p = \langle b \rangle$ of an order-$p^2$ ring with $R^+ = \langle a, b \rangle \simeq
  \mathbb{Z}_p \times \mathbb{Z}_p$, together with their order-$p$ cyclicity, pairwise trivial
  intersection, union coverage, and unique exhaustiveness over all proper nontrivial additive
  subgroups.
- `Papers.«arxiv-2508.05455».isLeftIdealCoverable_iff_orderPSquareSubgroup`,
  `Papers.«arxiv-2508.05455».isLeftIdealCoverable_iff_exists_leftIdeal`,
  `Papers.«arxiv-2508.05455».leftIdealCoveringNumber_eq_of_isLeftIdealCoverable`,
  `Papers.«arxiv-2508.05455».isRightIdealCoverable_iff_orderPSquareSubgroup`,
  `Papers.«arxiv-2508.05455».isRightIdealCoverable_iff_exists_rightIdeal`,
  `Papers.«arxiv-2508.05455».rightIdealCoveringNumber_eq_of_isRightIdealCoverable`,
  `Papers.«arxiv-2508.05455».isTwoSidedIdealCoverable_iff_orderPSquareSubgroup`,
  `Papers.«arxiv-2508.05455».isTwoSidedIdealCoverable_iff_exists_twoSidedIdeal`,
  `Papers.«arxiv-2508.05455».twoSidedIdealCoveringNumber_eq_of_isCoverable`: left, right, and
  two-sided ideal coverability criteria and exact covering number $p + 1$ for order-$p^2$ rings with
  elementary abelian additive group.
- `Papers.«arxiv-2508.05455».idealCoveringNumbers_ringR1`,
  `Papers.«arxiv-2508.05455».idealCoveringNumbers_ringR2`,
  `Papers.«arxiv-2508.05455».idealCoveringNumbers_ringR3`,
  `Papers.«arxiv-2508.05455».idealCoveringNumbers_ringR4`,
  `Papers.«arxiv-2508.05455».idealCoveringNumbers_ringFamilies`,
  `Papers.«arxiv-2508.05455».exists_rings_idealCoveringNumbers`: exact additive, subring, left,
  right, and two-sided ideal covering numbers of $R_1(p), R_2(p), R_3(p), R_4(p)$ for every prime
  $p$, establishing the existence of four infinite families realizing all four combinations of
  finite ($p + 1$) and infinite ($\top$) ideal covering numbers.
- `Papers.«arxiv-2508.05455».coveringNumbers_subringX`,
  `Papers.«arxiv-2508.05455».coveringNumbers_subringY`,
  `Papers.«arxiv-2508.05455».coveringNumbers_subringZ`: all five covering invariants of the concrete
  matrix subrings $X$, $Y$, and $Z$.

## Source correspondence

- `rings-unions-of-ideals-v2.tex` (`arXiv:2508.05455v2`):
  - Section 1, Equation (1.1) (`\label{ineq}`, lines 54–56):
    `coveringNumber_chain_inequalities`.
  - Section 1, Theorem 1.1 (`\label{main}`, lines 60–68) and Section 2, proof of Theorem 1.1
    (lines 133–137): `not_rightMul_mem_orderPSquareSubgroup_zero_ringR2`,
    `not_leftMul_mem_orderPSquareSubgroup_zero_ringR3`, `idealCoveringNumbers_ringR1`,
    `idealCoveringNumbers_ringR2`, `idealCoveringNumbers_ringR3`, `idealCoveringNumbers_ringR4`,
    `idealCoveringNumbers_ringFamilies`, and `exists_rings_idealCoveringNumbers`.
  - Section 2, Lemma 2.1 (`\label{lem}`, lines 121–129): `orderPSquareSubgroup` and its structural
    and ideal-cover characterization theorems.
  - Section 2, proof of Corollary 1.2 (lines 148–153): covering numbers of `subringX`, `subringY`,
    and `subringZ`.
-/

@[expose] public section

namespace Papers.arxiv_2508_05455

/-! ### Fundamental chain of covering-number inequalities -/

/-- For every associative non-unital ring `R`, the additive subgroup covering number, non-unital
subring covering number, left and right ideal covering numbers, and two-sided ideal covering number
satisfy $\sigma(R^+) \le \sigma(R) \le \eta_\ell(R), \eta_r(R) \le \eta(R)$. -/
theorem coveringNumber_chain_inequalities (R : Type*) [NonUnitalRing R] :
    AddSubgroup.coveringNumber R ≤ NonUnitalSubring.coveringNumber R ∧
      NonUnitalSubring.coveringNumber R ≤ NonUnitalSubring.leftIdealCoveringNumber R ∧
      NonUnitalSubring.coveringNumber R ≤ NonUnitalSubring.rightIdealCoveringNumber R ∧
      NonUnitalSubring.leftIdealCoveringNumber R ≤ TwoSidedIdeal.coveringNumber R ∧
      NonUnitalSubring.rightIdealCoveringNumber R ≤ TwoSidedIdeal.coveringNumber R :=
  ⟨NonUnitalSubring.addSubgroupCoveringNumber_le_coveringNumber R,
    NonUnitalSubring.coveringNumber_le_leftIdealCoveringNumber R,
    NonUnitalSubring.coveringNumber_le_rightIdealCoveringNumber R,
    NonUnitalSubring.leftIdealCoveringNumber_le_twoSidedIdealCoveringNumber R,
    NonUnitalSubring.rightIdealCoveringNumber_le_twoSidedIdealCoveringNumber R⟩

/-! ### Subgroup enumeration and ideal covers of rings of order $p^2$ -/

/-- The `p + 1` cyclic additive subgroups $I_0 = \langle a \rangle$,
$I_j = \langle a + jb \rangle$ ($1 \le j \le p - 1$), and $I_p = \langle b \rangle$ generated by
two elements `a, b` of an additive commutative group `R`, indexed by `Fin (p + 1)`. -/
def orderPSquareSubgroup (p : ℕ) {R : Type*} [AddCommGroup R] (a b : R) (i : Fin (p + 1)) :
    AddSubgroup R :=
  if (i : ℕ) < p then AddSubgroup.zmultiples (a + (i : ℕ) • b)
  else AddSubgroup.zmultiples b

/-- Definitional unfolding of `orderPSquareSubgroup`. -/
theorem orderPSquareSubgroup_def (p : ℕ) {R : Type*} [AddCommGroup R] (a b : R)
    (i : Fin (p + 1)) :
    orderPSquareSubgroup p a b i =
      if (i : ℕ) < p then AddSubgroup.zmultiples (a + (i : ℕ) • b)
      else AddSubgroup.zmultiples b := rfl

/-- For nonzero `p`, the `0`-th subgroup `orderPSquareSubgroup p a b 0` is
`AddSubgroup.zmultiples a` ($I_0 = \langle a \rangle$). -/
@[simp, grind =]
theorem orderPSquareSubgroup_zero (p : ℕ) [NeZero p] {R : Type*} [AddCommGroup R] (a b : R) :
    orderPSquareSubgroup p a b 0 = AddSubgroup.zmultiples a := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  simp [orderPSquareSubgroup, hp]

/-- For `j : Fin p`, `orderPSquareSubgroup p a b j.castSucc` is
`AddSubgroup.zmultiples (a + (j : ℕ) • b)` ($I_j = \langle a + jb \rangle$). -/
@[simp, grind =]
theorem orderPSquareSubgroup_castSucc (p : ℕ) {R : Type*} [AddCommGroup R] (a b : R) (j : Fin p) :
    orderPSquareSubgroup p a b j.castSucc = AddSubgroup.zmultiples (a + (j : ℕ) • b) := by
  simp [orderPSquareSubgroup, Fin.val_castSucc, j.isLt]

/-- At `Fin.last p`, `orderPSquareSubgroup p a b (Fin.last p)` is `AddSubgroup.zmultiples b`
($I_p = \langle b \rangle$). -/
@[simp, grind =]
theorem orderPSquareSubgroup_last (p : ℕ) {R : Type*} [AddCommGroup R] (a b : R) :
    orderPSquareSubgroup p a b (Fin.last p) = AddSubgroup.zmultiples b := by
  simp [orderPSquareSubgroup]

/-- Every `orderPSquareSubgroup p a b i` is a cyclic additive group. -/
theorem isAddCyclic_orderPSquareSubgroup (p : ℕ) {R : Type*} [AddCommGroup R] (a b : R)
    (i : Fin (p + 1)) : IsAddCyclic (orderPSquareSubgroup p a b i) := by
  by_cases hi : (i : ℕ) < p
  · rw [orderPSquareSubgroup, ite_eq_left hi]
    infer_instance
  · rw [orderPSquareSubgroup, ite_eq_right hi]
    infer_instance

private lemma p_nsmul_eq_zero_of_addEquiv_zmod_prod {R : Type*} [AddCommGroup R] {p : ℕ}
    (hiso : Nonempty (R ≃+ ZMod p × ZMod p)) (r : R) : p • r = 0 := by
  obtain ⟨e₀⟩ := hiso
  apply e₀.injective
  rw [map_nsmul, map_zero]
  ext <;> simp

private def orderPSquareAddHom {R : Type*} [AddCommGroup R] {p : ℕ} [NeZero p] {a b : R}
    (hpa : p • a = 0) (hpb : p • b = 0) : ZMod p × ZMod p →+ R where
  toFun q := q.1.val • a + q.2.val • b
  map_zero' := by simp
  map_add' q₁ q₂ := by
    have hval : ∀ {s : R}, p • s = 0 → ∀ x y : ZMod p,
        (x + y).val • s = x.val • s + y.val • s := fun {s} hs x y ↦ by
      calc (x + y).val • s
        _ = ((x.val + y.val) % p) • s := by rw [ZMod.val_add]
        _ = ((x.val + y.val) % p) • s + (((x.val + y.val) / p) * p) • s := by
            rw [mul_smul, hs, smul_zero, add_zero]
        _ = ((x.val + y.val) % p + p * ((x.val + y.val) / p)) • s := by
            rw [mul_comm _ p, add_smul]
        _ = (x.val + y.val) • s := by rw [Nat.mod_add_div]
        _ = x.val • s + y.val • s := add_smul x.val y.val s
    simp only [Prod.fst_add, Prod.snd_add, hval hpa, hval hpb]
    abel

private lemma map_zmultiples_eq {A B : Type*} [AddGroup A] [AddGroup B] (f : A →+ B) (g : A) :
    (AddSubgroup.zmultiples g).map f = AddSubgroup.zmultiples (f g) := by
  ext y
  simp only [AddSubgroup.mem_map, AddSubgroup.mem_zmultiples_iff]
  exact ⟨fun ⟨x, ⟨k, hx⟩, hxy⟩ ↦ ⟨k, by rw [← hxy, ← hx, map_zsmul]⟩,
    fun ⟨k, hk⟩ ↦ ⟨k • g, ⟨k, rfl⟩, by rw [map_zsmul, hk]⟩⟩

/-- Internal coordinate equivalence `ZMod p × ZMod p ≃+ R` carrying `(1, 0) ↦ a`, `(0, 1) ↦ b`,
and each `AddSubgroup.zmodPlaneLine p i` onto `orderPSquareSubgroup p a b i`. -/
private theorem exists_addEquiv_map_zmodPlaneLine {R : Type*} [AddCommGroup R] {p : ℕ}
    (hp : p.Prime) {a b : R} (hgen : AddSubgroup.closure ({a, b} : Set R) = ⊤)
    (hiso : Nonempty (R ≃+ ZMod p × ZMod p)) :
    ∃ e : ZMod p × ZMod p ≃+ R,
      e (1, 0) = a ∧ e (0, 1) = b ∧
        ∀ i : Fin (p + 1),
          (AddSubgroup.zmodPlaneLine p i).map e.toAddMonoidHom =
            orderPSquareSubgroup p a b i := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  have hpa : p • a = 0 := p_nsmul_eq_zero_of_addEquiv_zmod_prod hiso a
  have hpb : p • b = 0 := p_nsmul_eq_zero_of_addEquiv_zmod_prod hiso b
  let φ : ZMod p × ZMod p →+ R := orderPSquareAddHom hpa hpb
  have h10 : φ (1, 0) = a := by simp [φ, orderPSquareAddHom, ZMod.val_one]
  have h01 : φ (0, 1) = b := by simp [φ, orderPSquareAddHom, ZMod.val_one]
  have hrange : φ.range = ⊤ := by
    rw [eq_top_iff, ← hgen, AddSubgroup.closure_le, Set.insert_subset_iff,
      Set.singleton_subset_iff]
    exact ⟨⟨(1, 0), h10⟩, ⟨(0, 1), h01⟩⟩
  have hsurj : Function.Surjective φ := AddMonoidHom.range_eq_top.mp hrange
  obtain ⟨e₀⟩ := hiso
  have hcomp_bij : Function.Bijective (e₀ ∘ φ) :=
    Finite.surjective_iff_bijective.mp (e₀.surjective.comp hsurj)
  let e : ZMod p × ZMod p ≃+ R := AddEquiv.ofBijective φ ⟨hcomp_bij.1.of_comp, hsurj⟩
  have he_apply : ∀ q : ZMod p × ZMod p, e q = q.1.val • a + q.2.val • b := fun _ ↦ rfl
  refine ⟨e, h10, h01, fun i ↦ ?_⟩
  by_cases hi : (i : ℕ) < p
  · rw [AddSubgroup.zmodPlaneLine_def, ite_eq_left hi, orderPSquareSubgroup, ite_eq_left hi,
      map_zmultiples_eq]
    exact congrArg AddSubgroup.zmultiples (by
      rw [AddEquiv.coe_toAddMonoidHom, he_apply, ZMod.val_one, ZMod.val_natCast_of_lt hi,
        one_smul])
  · rw [AddSubgroup.zmodPlaneLine_def, ite_eq_right hi, orderPSquareSubgroup, ite_eq_right hi,
      map_zmultiples_eq]
    exact congrArg AddSubgroup.zmultiples h01

private def zmodPlaneLineAddEquiv (p : ℕ) [Fact p.Prime] (i : Fin (p + 1)) :
    AddSubgroup.zmodPlaneLine p i ≃+ ZMod p :=
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  if hi : (i : ℕ) < p then
    { toFun := fun v ↦ v.1.1
      invFun := fun x ↦ ⟨(x, ((i : ℕ) : ZMod p) * x),
        by simp [AddSubgroup.mem_zmodPlaneLine_iff, hi]⟩
      left_inv := fun ⟨⟨x, y⟩, hv⟩ ↦ by
        have hy : y = ((i : ℕ) : ZMod p) * x := by
          simpa [AddSubgroup.mem_zmodPlaneLine_iff, hi] using hv
        ext <;> simp [hy]
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  else
    { toFun := fun v ↦ v.1.2
      invFun := fun y ↦ ⟨(0, y), by simp [AddSubgroup.mem_zmodPlaneLine_iff, hi]⟩
      left_inv := fun ⟨⟨x, y⟩, hv⟩ ↦ by
        have hx : x = 0 := by simpa [AddSubgroup.mem_zmodPlaneLine_iff, hi] using hv
        ext <;> simp [hx]
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }

private def addSubgroupMapAddEquiv {A B : Type*} [AddGroup A] [AddGroup B] (e : A ≃+ B)
    {K : AddSubgroup A} {L : AddSubgroup B} (hKL : K.map e.toAddMonoidHom = L) : K ≃+ L where
  toFun x := ⟨e x.1, hKL ▸ ⟨x.1, x.2, rfl⟩⟩
  invFun y := ⟨e.symm y.1, by
    have hyK : y.1 ∈ K.map e.toAddMonoidHom := by rw [hKL]; exact y.2
    obtain ⟨x, hx, hxy⟩ := AddSubgroup.mem_map.mp hyK
    have hxe : e.symm y.1 = x := by rw [← hxy, AddEquiv.coe_toAddMonoidHom, e.symm_apply_apply]
    exact hxe ▸ hx⟩
  left_inv x := by ext; exact e.symm_apply_apply x.1
  right_inv y := by ext; exact e.apply_symm_apply y.1
  map_add' x₁ x₂ := by ext; exact map_add e x₁.1 x₂.1

section OrderPSquareRing

variable {R : Type*} [NonUnitalRing R] {p : ℕ}

/-- In a ring `R` of order $p^2$ with $R^+ = \langle a, b \rangle \simeq \mathbb{Z}_p \times
\mathbb{Z}_p$ for a prime `p`, every `orderPSquareSubgroup p a b i` is nontrivial (`≠ ⊥`). -/
theorem orderPSquareSubgroup_ne_bot (hp : p.Prime) {a b : R}
    (hgen : AddSubgroup.closure ({a, b} : Set R) = ⊤)
    (hiso : Nonempty (R ≃+ ZMod p × ZMod p)) (i : Fin (p + 1)) :
    orderPSquareSubgroup p a b i ≠ ⊥ := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨e, -, -, hmap⟩ := exists_addEquiv_map_zmodPlaneLine hp hgen hiso
  rw [← hmap i]
  intro hbot
  apply AddSubgroup.zmodPlaneLine_ne_bot p i
  rw [eq_bot_iff]
  intro x hx
  have hex : e x ∈ (⊥ : AddSubgroup R) := hbot ▸ ⟨x, hx, rfl⟩
  rw [AddSubgroup.mem_bot] at hex ⊢
  exact e.injective (hex.trans (map_zero e).symm)

/-- In a ring `R` of order $p^2$ with $R^+ = \langle a, b \rangle \simeq \mathbb{Z}_p \times
\mathbb{Z}_p$ for a prime `p`, every `orderPSquareSubgroup p a b i` is a proper subgroup (`≠ ⊤`). -/
theorem orderPSquareSubgroup_ne_top (hp : p.Prime) {a b : R}
    (hgen : AddSubgroup.closure ({a, b} : Set R) = ⊤)
    (hiso : Nonempty (R ≃+ ZMod p × ZMod p)) (i : Fin (p + 1)) :
    orderPSquareSubgroup p a b i ≠ ⊤ := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨e, -, -, hmap⟩ := exists_addEquiv_map_zmodPlaneLine hp hgen hiso
  rw [← hmap i]
  intro htop
  apply AddSubgroup.zmodPlaneLine_ne_top p i
  rw [eq_top_iff]
  intro x _
  have hex : e x ∈ (AddSubgroup.zmodPlaneLine p i).map e.toAddMonoidHom := by
    rw [htop]; trivial
  obtain ⟨y, hy, hye⟩ := AddSubgroup.mem_map.mp hex
  exact e.injective hye ▸ hy

/-- In a ring `R` of order $p^2$ with $R^+ = \langle a, b \rangle \simeq \mathbb{Z}_p \times
\mathbb{Z}_p$ for a prime `p`, every `orderPSquareSubgroup p a b i` is additively isomorphic to the
cyclic group `ZMod p` of order `p`. -/
theorem nonempty_orderPSquareSubgroup_addEquiv_zmod (hp : p.Prime) {a b : R}
    (hgen : AddSubgroup.closure ({a, b} : Set R) = ⊤)
    (hiso : Nonempty (R ≃+ ZMod p × ZMod p)) (i : Fin (p + 1)) :
    Nonempty (orderPSquareSubgroup p a b i ≃+ ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨e, -, -, hmap⟩ := exists_addEquiv_map_zmodPlaneLine hp hgen hiso
  exact ⟨(addSubgroupMapAddEquiv e (hmap i)).symm.trans (zmodPlaneLineAddEquiv p i)⟩

/-- In a ring `R` of order $p^2$ with $R^+ = \langle a, b \rangle \simeq \mathbb{Z}_p \times
\mathbb{Z}_p$ for a prime `p`, every `orderPSquareSubgroup p a b i` has cardinality `p`. -/
theorem natCard_orderPSquareSubgroup (hp : p.Prime) {a b : R}
    (hgen : AddSubgroup.closure ({a, b} : Set R) = ⊤)
    (hiso : Nonempty (R ≃+ ZMod p × ZMod p)) (i : Fin (p + 1)) :
    Nat.card (orderPSquareSubgroup p a b i) = p := by
  obtain ⟨f⟩ := nonempty_orderPSquareSubgroup_addEquiv_zmod hp hgen hiso i
  rw [Nat.card_congr f.toEquiv, Nat.card_zmod]

/-- Distinct subgroups in `orderPSquareSubgroup p a b` have trivial intersection. -/
theorem orderPSquareSubgroup_inf_eq_bot (hp : p.Prime) {a b : R}
    (hgen : AddSubgroup.closure ({a, b} : Set R) = ⊤)
    (hiso : Nonempty (R ≃+ ZMod p × ZMod p)) {i j : Fin (p + 1)} (hij : i ≠ j) :
    orderPSquareSubgroup p a b i ⊓ orderPSquareSubgroup p a b j = ⊥ := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨e, -, -, hmap⟩ := exists_addEquiv_map_zmodPlaneLine hp hgen hiso
  rw [← hmap i, ← hmap j, eq_bot_iff]
  intro r ⟨⟨x₁, hx₁, hx₁r⟩, ⟨x₂, hx₂, hx₂r⟩⟩
  have hx12 : x₁ = x₂ := e.injective (hx₁r.trans hx₂r.symm)
  have hx0 : x₁ ∈ AddSubgroup.zmodPlaneLine p i ⊓ AddSubgroup.zmodPlaneLine p j :=
    ⟨hx₁, hx12 ▸ hx₂⟩
  rw [AddSubgroup.zmodPlaneLine_inf_eq_bot p hij, AddSubgroup.mem_bot] at hx0
  rw [AddSubgroup.mem_bot, ← hx₁r, hx0, map_zero]

/-- The family `orderPSquareSubgroup p a b : Fin (p + 1) → AddSubgroup R` is pairwise distinct. -/
theorem orderPSquareSubgroup_injective (hp : p.Prime) {a b : R}
    (hgen : AddSubgroup.closure ({a, b} : Set R) = ⊤)
    (hiso : Nonempty (R ≃+ ZMod p × ZMod p)) :
    Function.Injective (orderPSquareSubgroup p a b) := by
  intro i j hij
  by_contra hne
  have hinf := orderPSquareSubgroup_inf_eq_bot hp hgen hiso hne
  rw [hij, inf_idem] at hinf
  exact orderPSquareSubgroup_ne_bot hp hgen hiso j hinf

/-- The union of the `p + 1` subgroups `orderPSquareSubgroup p a b i` covers all of `R`. -/
theorem iUnion_orderPSquareSubgroup (hp : p.Prime) {a b : R}
    (hgen : AddSubgroup.closure ({a, b} : Set R) = ⊤)
    (hiso : Nonempty (R ≃+ ZMod p × ZMod p)) :
    (⋃ i : Fin (p + 1), (orderPSquareSubgroup p a b i : Set R)) = Set.univ := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨e, -, -, hmap⟩ := exists_addEquiv_map_zmodPlaneLine hp hgen hiso
  ext r
  simp only [Set.mem_iUnion, SetLike.mem_coe, Set.mem_univ, iff_true]
  have hmem : e.symm r ∈ ⋃ i : Fin (p + 1),
      (AddSubgroup.zmodPlaneLine p i : Set (ZMod p × ZMod p)) :=
    (AddSubgroup.iUnion_zmodPlaneLine p).symm ▸ Set.mem_univ (e.symm r)
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hmem
  refine ⟨i, ?_⟩
  rw [← hmap i]
  exact ⟨e.symm r, hi, e.apply_symm_apply r⟩

/-- Exhaustiveness: every proper nontrivial additive subgroup `H` of `R` (`H ≠ ⊥` and `H ≠ ⊤`)
equals `orderPSquareSubgroup p a b i` for some `i : Fin (p + 1)`. -/
theorem eq_orderPSquareSubgroup_of_ne_bot_of_ne_top (hp : p.Prime) {a b : R}
    (hgen : AddSubgroup.closure ({a, b} : Set R) = ⊤)
    (hiso : Nonempty (R ≃+ ZMod p × ZMod p)) {H : AddSubgroup R} (hbot : H ≠ ⊥) (htop : H ≠ ⊤) :
    ∃ i : Fin (p + 1), H = orderPSquareSubgroup p a b i := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨e, -, -, hmap⟩ := exists_addEquiv_map_zmodPlaneLine hp hgen hiso
  let K : AddSubgroup (ZMod p × ZMod p) := H.comap e.toAddMonoidHom
  have hKbot : K ≠ ⊥ := by
    intro hKb
    apply hbot
    rw [eq_bot_iff]
    intro r hr
    have hsymm : e.symm r ∈ K := by
      change e (e.symm r) ∈ H
      rwa [e.apply_symm_apply]
    rw [hKb, AddSubgroup.mem_bot] at hsymm
    rw [AddSubgroup.mem_bot, ← e.apply_symm_apply r, hsymm, map_zero]
  have hKtop : K ≠ ⊤ := by
    intro hKt
    apply htop
    rw [eq_top_iff]
    intro r _
    have hsymm : e.symm r ∈ K := by rw [hKt]; trivial
    change e (e.symm r) ∈ H at hsymm
    rwa [e.apply_symm_apply] at hsymm
  obtain ⟨i, hi⟩ := AddSubgroup.eq_zmodPlaneLine_of_ne_bot_of_ne_top hKbot hKtop
  refine ⟨i, ?_⟩
  rw [← hmap i, ← hi]
  ext r
  simp only [K, AddSubgroup.mem_map, AddSubgroup.mem_comap, AddEquiv.coe_toAddMonoidHom]
  exact ⟨fun hr ↦ ⟨e.symm r, by rwa [e.apply_symm_apply], e.apply_symm_apply r⟩,
    fun ⟨x, hx, hxr⟩ ↦ hxr ▸ hx⟩

/-- Uniqueness-enhanced exhaustiveness: every proper nontrivial additive subgroup `H` of `R`
(`H ≠ ⊥` and `H ≠ ⊤`) equals `orderPSquareSubgroup p a b i` for a unique `i : Fin (p + 1)`. -/
theorem existsUnique_orderPSquareSubgroup_of_ne_bot_of_ne_top (hp : p.Prime) {a b : R}
    (hgen : AddSubgroup.closure ({a, b} : Set R) = ⊤)
    (hiso : Nonempty (R ≃+ ZMod p × ZMod p)) {H : AddSubgroup R} (hbot : H ≠ ⊥) (htop : H ≠ ⊤) :
    ∃! i : Fin (p + 1), H = orderPSquareSubgroup p a b i := by
  obtain ⟨i, rfl⟩ := eq_orderPSquareSubgroup_of_ne_bot_of_ne_top hp hgen hiso hbot htop
  exact ⟨i, rfl, fun j hj ↦ orderPSquareSubgroup_injective hp hgen hiso hj.symm⟩

/-- In any finite proper additive subgroup cover `(H j)_{j : Fin n}` of `R`, each of the `p + 1`
subgroups `orderPSquareSubgroup p a b i` appears among the `H j`. -/
private theorem exists_eq_of_proper_addSubgroup_cover (hp : p.Prime) {a b : R}
    (hgen : AddSubgroup.closure ({a, b} : Set R) = ⊤)
    (hiso : Nonempty (R ≃+ ZMod p × ZMod p)) {n : ℕ} (H : Fin n → AddSubgroup R)
    (hproper : ∀ j, H j ≠ ⊤) (hcov : (⋃ j, (H j : Set R)) = Set.univ) (i : Fin (p + 1)) :
    ∃ j : Fin n, H j = orderPSquareSubgroup p a b i := by
  have hneb : orderPSquareSubgroup p a b i ≠ ⊥ :=
    orderPSquareSubgroup_ne_bot hp hgen hiso i
  have ⟨g, hgi, hg0⟩ : ∃ g ∈ orderPSquareSubgroup p a b i, g ≠ 0 := by
    by_contra! hall
    exact hneb (eq_bot_iff.mpr fun x hx ↦ AddSubgroup.mem_bot.mpr (hall x hx))
  obtain ⟨j, hgj⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ g)
  have hHj_bot : H j ≠ ⊥ := fun hb ↦ hg0 (AddSubgroup.mem_bot.mp (hb ▸ hgj))
  obtain ⟨k, hk⟩ := eq_orderPSquareSubgroup_of_ne_bot_of_ne_top hp hgen hiso hHj_bot (hproper j)
  have hik : i = k := by
    by_contra hne
    have hinf := orderPSquareSubgroup_inf_eq_bot hp hgen hiso hne
    have hg_inf : g ∈ orderPSquareSubgroup p a b i ⊓ orderPSquareSubgroup p a b k :=
      ⟨hgi, hk ▸ hgj⟩
    rw [hinf, AddSubgroup.mem_bot] at hg_inf
    exact hg0 hg_inf
  exact ⟨j, hik ▸ hk⟩

/-- Bundled left ideal constructed from `orderPSquareSubgroup p a b i` when closed under ambient
left multiplication. -/
def orderPSquareLeftIdeal (p : ℕ) (a b : R)
    (hl : ∀ i : Fin (p + 1), ∀ r : R, ∀ x ∈ orderPSquareSubgroup p a b i,
      r * x ∈ orderPSquareSubgroup p a b i)
    (i : Fin (p + 1)) : NonUnitalSubring R where
  carrier := (orderPSquareSubgroup p a b i : Set R)
  zero_mem' := (orderPSquareSubgroup p a b i).zero_mem
  add_mem' hx hy := (orderPSquareSubgroup p a b i).add_mem hx hy
  neg_mem' hx := (orderPSquareSubgroup p a b i).neg_mem hx
  mul_mem' {x y} _ hy := hl i x y hy

@[simp]
theorem coe_orderPSquareLeftIdeal (p : ℕ) (a b : R)
    (hl : ∀ i : Fin (p + 1), ∀ r : R, ∀ x ∈ orderPSquareSubgroup p a b i,
      r * x ∈ orderPSquareSubgroup p a b i)
    (i : Fin (p + 1)) :
    (orderPSquareLeftIdeal p a b hl i : Set R) = (orderPSquareSubgroup p a b i : Set R) := rfl

@[simp]
theorem toAddSubgroup_orderPSquareLeftIdeal (p : ℕ) (a b : R)
    (hl : ∀ i : Fin (p + 1), ∀ r : R, ∀ x ∈ orderPSquareSubgroup p a b i,
      r * x ∈ orderPSquareSubgroup p a b i)
    (i : Fin (p + 1)) :
    (orderPSquareLeftIdeal p a b hl i).toAddSubgroup = orderPSquareSubgroup p a b i := rfl

theorem isLeftIdeal_orderPSquareLeftIdeal (p : ℕ) (a b : R)
    (hl : ∀ i : Fin (p + 1), ∀ r : R, ∀ x ∈ orderPSquareSubgroup p a b i,
      r * x ∈ orderPSquareSubgroup p a b i)
    (i : Fin (p + 1)) :
    (orderPSquareLeftIdeal p a b hl i).IsLeftIdeal :=
  fun {r x} hx ↦ hl i r x hx

/-- When every `orderPSquareSubgroup p a b i` is closed under left multiplication, the resulting
family of `p + 1` left ideals forms a proper left-ideal cover of `R`. -/
theorem isProperLeftIdealCover_orderPSquareLeftIdeal (hp : p.Prime) {a b : R}
    (hgen : AddSubgroup.closure ({a, b} : Set R) = ⊤)
    (hiso : Nonempty (R ≃+ ZMod p × ZMod p))
    (hl : ∀ i : Fin (p + 1), ∀ r : R, ∀ x ∈ orderPSquareSubgroup p a b i,
      r * x ∈ orderPSquareSubgroup p a b i) :
    NonUnitalSubring.IsProperLeftIdealCover Finset.univ (orderPSquareLeftIdeal p a b hl) := by
  rw [NonUnitalSubring.isProperLeftIdealCover_iff]
  refine ⟨fun i _ ↦ ⟨isLeftIdeal_orderPSquareLeftIdeal p a b hl i, fun htop ↦ ?_⟩, ?_⟩
  · exact orderPSquareSubgroup_ne_top hp hgen hiso i (congrArg NonUnitalSubring.toAddSubgroup htop)
  · simpa [coe_orderPSquareLeftIdeal] using iUnion_orderPSquareSubgroup hp hgen hiso

/-- Left-ideal coverability criterion for an order-$p^2$ ring with
$R^+ = \langle a, b \rangle \simeq \mathbb{Z}_p \times \mathbb{Z}_p$: `R` is coverable by proper
left ideals if and only if each `orderPSquareSubgroup p a b i` is closed under left multiplication
by `R`. -/
theorem isLeftIdealCoverable_iff_orderPSquareSubgroup (hp : p.Prime) {a b : R}
    (hgen : AddSubgroup.closure ({a, b} : Set R) = ⊤)
    (hiso : Nonempty (R ≃+ ZMod p × ZMod p)) :
    NonUnitalSubring.IsLeftIdealCoverable R ↔
      ∀ i : Fin (p + 1), ∀ r : R, ∀ x ∈ orderPSquareSubgroup p a b i,
        r * x ∈ orderPSquareSubgroup p a b i := by
  constructor
  · intro hcov i r x hx
    rw [NonUnitalSubring.isLeftIdealCoverable_iff] at hcov
    obtain ⟨n, L, hproper, hcov⟩ := hcov
    obtain ⟨j, hj⟩ := exists_eq_of_proper_addSubgroup_cover hp hgen hiso
      (fun j ↦ (L j).toAddSubgroup)
      (fun j htop ↦ (hproper j).2 (NonUnitalSubring.toAddSubgroup_injective htop)) hcov i
    have hxL : x ∈ L j := by
      change x ∈ (L j).toAddSubgroup
      rwa [hj]
    have hrxL : r * x ∈ L j := (hproper j).1 hxL
    change r * x ∈ (orderPSquareSubgroup p a b i)
    rwa [← hj]
  · intro hl
    have hcov := NonUnitalSubring.isProperLeftIdealCover_iff.mp
      (isProperLeftIdealCover_orderPSquareLeftIdeal hp hgen hiso hl)
    rw [NonUnitalSubring.isLeftIdealCoverable_iff]
    exact ⟨p + 1, orderPSquareLeftIdeal p a b hl,
      fun i ↦ hcov.1 i (Finset.mem_univ i), by simpa using hcov.2⟩

/-- Bundled left-ideal coverability criterion: `R` is coverable by proper left ideals if and only
if every `orderPSquareSubgroup p a b i` is the underlying additive subgroup of a left ideal of
`R`. -/
theorem isLeftIdealCoverable_iff_exists_leftIdeal (hp : p.Prime) {a b : R}
    (hgen : AddSubgroup.closure ({a, b} : Set R) = ⊤)
    (hiso : Nonempty (R ≃+ ZMod p × ZMod p)) :
    NonUnitalSubring.IsLeftIdealCoverable R ↔
      ∀ i : Fin (p + 1), ∃ L : NonUnitalSubring R,
        L.IsLeftIdeal ∧ L.toAddSubgroup = orderPSquareSubgroup p a b i := by
  rw [isLeftIdealCoverable_iff_orderPSquareSubgroup hp hgen hiso]
  constructor
  · intro hl i
    exact ⟨orderPSquareLeftIdeal p a b hl i, isLeftIdeal_orderPSquareLeftIdeal p a b hl i, rfl⟩
  · intro hex i r x hx
    obtain ⟨L, hL, hEq⟩ := hex i
    have hxL : x ∈ L := by
      change x ∈ L.toAddSubgroup
      rwa [hEq]
    change r * x ∈ orderPSquareSubgroup p a b i
    rw [← hEq]
    exact hL hxL

/-- Minimality of the `(p + 1)`-element left-ideal cover: whenever an order-$p^2$ ring with
$R^+ = \langle a, b \rangle \simeq \mathbb{Z}_p \times \mathbb{Z}_p$ is left-ideal coverable, its
left ideal covering number and subring covering number both equal `p + 1`. -/
theorem leftIdealCoveringNumber_eq_of_isLeftIdealCoverable (hp : p.Prime) {a b : R}
    (hgen : AddSubgroup.closure ({a, b} : Set R) = ⊤)
    (hiso : Nonempty (R ≃+ ZMod p × ZMod p))
    (hcov : NonUnitalSubring.IsLeftIdealCoverable R) :
    NonUnitalSubring.leftIdealCoveringNumber R = (p + 1 : ℕ) ∧
      NonUnitalSubring.coveringNumber R = (p + 1 : ℕ) := by
  have : Fact p.Prime := ⟨hp⟩
  have hl := (isLeftIdealCoverable_iff_orderPSquareSubgroup hp hgen hiso).mp hcov
  have hpc := NonUnitalSubring.isProperLeftIdealCover_iff.mp
    (isProperLeftIdealCover_orderPSquareLeftIdeal hp hgen hiso hl)
  have hle : NonUnitalSubring.leftIdealCoveringNumber R ≤ (p + 1 : ℕ) :=
    NonUnitalSubring.leftIdealCoveringNumber_le_of_cover (orderPSquareLeftIdeal p a b hl)
      (fun i ↦ hpc.1 i (Finset.mem_univ i)) (by simpa using hpc.2)
  obtain ⟨e₀⟩ := hiso
  have hadd : AddSubgroup.coveringNumber R = (p + 1 : ℕ) := by
    rw [e₀.addSubgroupCoveringNumber_eq, AddSubgroup.coveringNumber_zmod_prod_zmod p]
  have h1 := NonUnitalSubring.addSubgroupCoveringNumber_le_coveringNumber R
  have h2 := NonUnitalSubring.coveringNumber_le_leftIdealCoveringNumber R
  rw [hadd] at h1
  exact ⟨le_antisymm hle (h1.trans h2), le_antisymm (h2.trans hle) h1⟩

/-- Bundled right ideal constructed from `orderPSquareSubgroup p a b i` when closed under ambient
right multiplication. -/
def orderPSquareRightIdeal (p : ℕ) (a b : R)
    (hr : ∀ i : Fin (p + 1), ∀ r : R, ∀ x ∈ orderPSquareSubgroup p a b i,
      x * r ∈ orderPSquareSubgroup p a b i)
    (i : Fin (p + 1)) : NonUnitalSubring R where
  carrier := (orderPSquareSubgroup p a b i : Set R)
  zero_mem' := (orderPSquareSubgroup p a b i).zero_mem
  add_mem' hx hy := (orderPSquareSubgroup p a b i).add_mem hx hy
  neg_mem' hx := (orderPSquareSubgroup p a b i).neg_mem hx
  mul_mem' {x y} hx _ := hr i y x hx

@[simp]
theorem coe_orderPSquareRightIdeal (p : ℕ) (a b : R)
    (hr : ∀ i : Fin (p + 1), ∀ r : R, ∀ x ∈ orderPSquareSubgroup p a b i,
      x * r ∈ orderPSquareSubgroup p a b i)
    (i : Fin (p + 1)) :
    (orderPSquareRightIdeal p a b hr i : Set R) = (orderPSquareSubgroup p a b i : Set R) := rfl

@[simp]
theorem toAddSubgroup_orderPSquareRightIdeal (p : ℕ) (a b : R)
    (hr : ∀ i : Fin (p + 1), ∀ r : R, ∀ x ∈ orderPSquareSubgroup p a b i,
      x * r ∈ orderPSquareSubgroup p a b i)
    (i : Fin (p + 1)) :
    (orderPSquareRightIdeal p a b hr i).toAddSubgroup = orderPSquareSubgroup p a b i := rfl

theorem isRightIdeal_orderPSquareRightIdeal (p : ℕ) (a b : R)
    (hr : ∀ i : Fin (p + 1), ∀ r : R, ∀ x ∈ orderPSquareSubgroup p a b i,
      x * r ∈ orderPSquareSubgroup p a b i)
    (i : Fin (p + 1)) :
    (orderPSquareRightIdeal p a b hr i).IsRightIdeal :=
  fun {r x} hx ↦ hr i r x hx

/-- When every `orderPSquareSubgroup p a b i` is closed under right multiplication, the resulting
family of `p + 1` right ideals forms a proper right-ideal cover of `R`. -/
theorem isProperRightIdealCover_orderPSquareRightIdeal (hp : p.Prime) {a b : R}
    (hgen : AddSubgroup.closure ({a, b} : Set R) = ⊤)
    (hiso : Nonempty (R ≃+ ZMod p × ZMod p))
    (hr : ∀ i : Fin (p + 1), ∀ r : R, ∀ x ∈ orderPSquareSubgroup p a b i,
      x * r ∈ orderPSquareSubgroup p a b i) :
    NonUnitalSubring.IsProperRightIdealCover Finset.univ (orderPSquareRightIdeal p a b hr) := by
  rw [NonUnitalSubring.isProperRightIdealCover_iff]
  refine ⟨fun i _ ↦ ⟨isRightIdeal_orderPSquareRightIdeal p a b hr i, fun htop ↦ ?_⟩, ?_⟩
  · exact orderPSquareSubgroup_ne_top hp hgen hiso i (congrArg NonUnitalSubring.toAddSubgroup htop)
  · simpa [coe_orderPSquareRightIdeal] using iUnion_orderPSquareSubgroup hp hgen hiso

/-- Right-ideal coverability criterion for an order-$p^2$ ring with
$R^+ = \langle a, b \rangle \simeq \mathbb{Z}_p \times \mathbb{Z}_p$: `R` is coverable by proper
right ideals if and only if each `orderPSquareSubgroup p a b i` is closed under right
multiplication by `R`. -/
theorem isRightIdealCoverable_iff_orderPSquareSubgroup (hp : p.Prime) {a b : R}
    (hgen : AddSubgroup.closure ({a, b} : Set R) = ⊤)
    (hiso : Nonempty (R ≃+ ZMod p × ZMod p)) :
    NonUnitalSubring.IsRightIdealCoverable R ↔
      ∀ i : Fin (p + 1), ∀ r : R, ∀ x ∈ orderPSquareSubgroup p a b i,
        x * r ∈ orderPSquareSubgroup p a b i := by
  constructor
  · intro hcov i r x hx
    rw [NonUnitalSubring.isRightIdealCoverable_iff] at hcov
    obtain ⟨n, M, hproper, hcov⟩ := hcov
    obtain ⟨j, hj⟩ := exists_eq_of_proper_addSubgroup_cover hp hgen hiso
      (fun j ↦ (M j).toAddSubgroup)
      (fun j htop ↦ (hproper j).2 (NonUnitalSubring.toAddSubgroup_injective htop)) hcov i
    have hxM : x ∈ M j := by
      change x ∈ (M j).toAddSubgroup
      rwa [hj]
    have hxrM : x * r ∈ M j := (hproper j).1 hxM
    change x * r ∈ orderPSquareSubgroup p a b i
    rwa [← hj]
  · intro hr
    have hcov := NonUnitalSubring.isProperRightIdealCover_iff.mp
      (isProperRightIdealCover_orderPSquareRightIdeal hp hgen hiso hr)
    rw [NonUnitalSubring.isRightIdealCoverable_iff]
    exact ⟨p + 1, orderPSquareRightIdeal p a b hr,
      fun i ↦ hcov.1 i (Finset.mem_univ i), by simpa using hcov.2⟩

/-- Bundled right-ideal coverability criterion: `R` is coverable by proper right ideals if and only
if every `orderPSquareSubgroup p a b i` is the underlying additive subgroup of a right ideal of
`R`. -/
theorem isRightIdealCoverable_iff_exists_rightIdeal (hp : p.Prime) {a b : R}
    (hgen : AddSubgroup.closure ({a, b} : Set R) = ⊤)
    (hiso : Nonempty (R ≃+ ZMod p × ZMod p)) :
    NonUnitalSubring.IsRightIdealCoverable R ↔
      ∀ i : Fin (p + 1), ∃ M : NonUnitalSubring R,
        M.IsRightIdeal ∧ M.toAddSubgroup = orderPSquareSubgroup p a b i := by
  rw [isRightIdealCoverable_iff_orderPSquareSubgroup hp hgen hiso]
  constructor
  · intro hr i
    exact ⟨orderPSquareRightIdeal p a b hr i, isRightIdeal_orderPSquareRightIdeal p a b hr i, rfl⟩
  · intro hex i r x hx
    obtain ⟨M, hM, hEq⟩ := hex i
    have hxM : x ∈ M := by
      change x ∈ M.toAddSubgroup
      rwa [hEq]
    change x * r ∈ orderPSquareSubgroup p a b i
    rw [← hEq]
    exact hM hxM

/-- Minimality of the `(p + 1)`-element right-ideal cover: whenever an order-$p^2$ ring with
$R^+ = \langle a, b \rangle \simeq \mathbb{Z}_p \times \mathbb{Z}_p$ is right-ideal coverable, its
right ideal covering number and subring covering number both equal `p + 1`. -/
theorem rightIdealCoveringNumber_eq_of_isRightIdealCoverable (hp : p.Prime) {a b : R}
    (hgen : AddSubgroup.closure ({a, b} : Set R) = ⊤)
    (hiso : Nonempty (R ≃+ ZMod p × ZMod p))
    (hcov : NonUnitalSubring.IsRightIdealCoverable R) :
    NonUnitalSubring.rightIdealCoveringNumber R = (p + 1 : ℕ) ∧
      NonUnitalSubring.coveringNumber R = (p + 1 : ℕ) := by
  have : Fact p.Prime := ⟨hp⟩
  have hr := (isRightIdealCoverable_iff_orderPSquareSubgroup hp hgen hiso).mp hcov
  have hpc := NonUnitalSubring.isProperRightIdealCover_iff.mp
    (isProperRightIdealCover_orderPSquareRightIdeal hp hgen hiso hr)
  have hle : NonUnitalSubring.rightIdealCoveringNumber R ≤ (p + 1 : ℕ) :=
    NonUnitalSubring.rightIdealCoveringNumber_le_of_cover (orderPSquareRightIdeal p a b hr)
      (fun i ↦ hpc.1 i (Finset.mem_univ i)) (by simpa using hpc.2)
  obtain ⟨e₀⟩ := hiso
  have hadd : AddSubgroup.coveringNumber R = (p + 1 : ℕ) := by
    rw [e₀.addSubgroupCoveringNumber_eq, AddSubgroup.coveringNumber_zmod_prod_zmod p]
  have h1 := NonUnitalSubring.addSubgroupCoveringNumber_le_coveringNumber R
  have h2 := NonUnitalSubring.coveringNumber_le_rightIdealCoveringNumber R
  rw [hadd] at h1
  exact ⟨le_antisymm hle (h1.trans h2), le_antisymm (h2.trans hle) h1⟩

/-- Bundled two-sided ideal constructed from `orderPSquareSubgroup p a b i` when closed under both
left and right ambient multiplication. -/
def orderPSquareTwoSidedIdeal (p : ℕ) (a b : R)
    (hlr : ∀ i : Fin (p + 1), ∀ r : R, ∀ x ∈ orderPSquareSubgroup p a b i,
      r * x ∈ orderPSquareSubgroup p a b i ∧ x * r ∈ orderPSquareSubgroup p a b i)
    (i : Fin (p + 1)) : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' (orderPSquareSubgroup p a b i : Set R)
    (orderPSquareSubgroup p a b i).zero_mem
    (fun hx hy ↦ (orderPSquareSubgroup p a b i).add_mem hx hy)
    (fun hx ↦ (orderPSquareSubgroup p a b i).neg_mem hx)
    (fun {r x} hx ↦ (hlr i r x hx).1)
    (fun {x r} hx ↦ (hlr i r x hx).2)

@[simp]
theorem coe_orderPSquareTwoSidedIdeal (p : ℕ) (a b : R)
    (hlr : ∀ i : Fin (p + 1), ∀ r : R, ∀ x ∈ orderPSquareSubgroup p a b i,
      r * x ∈ orderPSquareSubgroup p a b i ∧ x * r ∈ orderPSquareSubgroup p a b i)
    (i : Fin (p + 1)) :
    (orderPSquareTwoSidedIdeal p a b hlr i : Set R) = (orderPSquareSubgroup p a b i : Set R) :=
  TwoSidedIdeal.coe_mk' ..

@[simp]
theorem toAddSubgroup_orderPSquareTwoSidedIdeal (p : ℕ) (a b : R)
    (hlr : ∀ i : Fin (p + 1), ∀ r : R, ∀ x ∈ orderPSquareSubgroup p a b i,
      r * x ∈ orderPSquareSubgroup p a b i ∧ x * r ∈ orderPSquareSubgroup p a b i)
    (i : Fin (p + 1)) :
    (orderPSquareTwoSidedIdeal p a b hlr i).toAddSubgroup = orderPSquareSubgroup p a b i := by
  ext x
  rw [TwoSidedIdeal.mem_toAddSubgroup, ← SetLike.mem_coe, coe_orderPSquareTwoSidedIdeal,
    SetLike.mem_coe]

/-- When every `orderPSquareSubgroup p a b i` is closed under both left and right multiplication,
the resulting family of `p + 1` two-sided ideals forms a proper two-sided ideal cover of `R`. -/
theorem isProperTwoSidedIdealCover_orderPSquareTwoSidedIdeal (hp : p.Prime) {a b : R}
    (hgen : AddSubgroup.closure ({a, b} : Set R) = ⊤)
    (hiso : Nonempty (R ≃+ ZMod p × ZMod p))
    (hlr : ∀ i : Fin (p + 1), ∀ r : R, ∀ x ∈ orderPSquareSubgroup p a b i,
      r * x ∈ orderPSquareSubgroup p a b i ∧ x * r ∈ orderPSquareSubgroup p a b i) :
    TwoSidedIdeal.IsProperCover Finset.univ (orderPSquareTwoSidedIdeal p a b hlr) := by
  rw [TwoSidedIdeal.isProperCover_iff]
  refine ⟨fun i _ htop ↦ orderPSquareSubgroup_ne_top hp hgen hiso i ?_, ?_⟩
  · rw [← toAddSubgroup_orderPSquareTwoSidedIdeal p a b hlr i, htop]
    ext x
    simp [TwoSidedIdeal.mem_toAddSubgroup]
  · simpa [coe_orderPSquareTwoSidedIdeal] using iUnion_orderPSquareSubgroup hp hgen hiso

/-- Two-sided ideal coverability criterion for an order-$p^2$ ring with
$R^+ = \langle a, b \rangle \simeq \mathbb{Z}_p \times \mathbb{Z}_p$: `R` is coverable by proper
two-sided ideals if and only if each `orderPSquareSubgroup p a b i` is closed under both left and
right multiplication by `R`. -/
theorem isTwoSidedIdealCoverable_iff_orderPSquareSubgroup (hp : p.Prime) {a b : R}
    (hgen : AddSubgroup.closure ({a, b} : Set R) = ⊤)
    (hiso : Nonempty (R ≃+ ZMod p × ZMod p)) :
    TwoSidedIdeal.IsCoverable R ↔
      ∀ i : Fin (p + 1), ∀ r : R, ∀ x ∈ orderPSquareSubgroup p a b i,
        r * x ∈ orderPSquareSubgroup p a b i ∧ x * r ∈ orderPSquareSubgroup p a b i := by
  constructor
  · intro hcov i r x hx
    rw [TwoSidedIdeal.isCoverable_iff] at hcov
    obtain ⟨n, I, hproper, hcov⟩ := hcov
    have hproper_add : ∀ j, (I j).toAddSubgroup ≠ ⊤ := fun j htop ↦ hproper j (by
      rw [eq_top_iff]
      intro y _
      exact TwoSidedIdeal.mem_toAddSubgroup.mp (htop ▸ trivial))
    have hcov_add : (⋃ j, ((I j).toAddSubgroup : Set R)) = Set.univ := by
      have hcoe : ∀ j, ((I j).toAddSubgroup : Set R) = (I j : Set R) := fun j ↦ by
        ext y; exact TwoSidedIdeal.mem_toAddSubgroup
      simpa only [hcoe] using hcov
    obtain ⟨j, hj⟩ := exists_eq_of_proper_addSubgroup_cover hp hgen hiso
      (fun j ↦ (I j).toAddSubgroup) hproper_add hcov_add i
    have hxS : x ∈ (I j).toNonUnitalSubring :=
      TwoSidedIdeal.mem_toNonUnitalSubring.mpr (TwoSidedIdeal.mem_toAddSubgroup.mp (hj ▸ hx))
    have hIj := (I j).isTwoSidedIdeal_toNonUnitalSubring
    refine ⟨?_, ?_⟩
    · rw [← hj, TwoSidedIdeal.mem_toAddSubgroup, ← TwoSidedIdeal.mem_toNonUnitalSubring]
      exact hIj.1 hxS
    · rw [← hj, TwoSidedIdeal.mem_toAddSubgroup, ← TwoSidedIdeal.mem_toNonUnitalSubring]
      exact hIj.2 hxS
  · intro hlr
    have hcov := TwoSidedIdeal.isProperCover_iff.mp
      (isProperTwoSidedIdealCover_orderPSquareTwoSidedIdeal hp hgen hiso hlr)
    rw [TwoSidedIdeal.isCoverable_iff]
    exact ⟨p + 1, orderPSquareTwoSidedIdeal p a b hlr,
      fun i ↦ hcov.1 i (Finset.mem_univ i), by simpa using hcov.2⟩

/-- Bundled two-sided ideal coverability criterion: `R` is coverable by proper two-sided ideals if
and only if every `orderPSquareSubgroup p a b i` is the underlying additive subgroup of a
`TwoSidedIdeal R`. -/
theorem isTwoSidedIdealCoverable_iff_exists_twoSidedIdeal (hp : p.Prime)
    {a b : R} (hgen : AddSubgroup.closure ({a, b} : Set R) = ⊤)
    (hiso : Nonempty (R ≃+ ZMod p × ZMod p)) :
    TwoSidedIdeal.IsCoverable R ↔
      ∀ i : Fin (p + 1), ∃ I : TwoSidedIdeal R,
        I.toAddSubgroup = orderPSquareSubgroup p a b i := by
  rw [isTwoSidedIdealCoverable_iff_orderPSquareSubgroup hp hgen hiso]
  constructor
  · intro hlr i
    exact ⟨orderPSquareTwoSidedIdeal p a b hlr i,
      toAddSubgroup_orderPSquareTwoSidedIdeal p a b hlr i⟩
  · intro hex i r x hx
    obtain ⟨I, hEq⟩ := hex i
    have hxS : x ∈ I.toNonUnitalSubring :=
      TwoSidedIdeal.mem_toNonUnitalSubring.mpr (TwoSidedIdeal.mem_toAddSubgroup.mp (hEq ▸ hx))
    have hI := I.isTwoSidedIdeal_toNonUnitalSubring
    rw [← hEq, TwoSidedIdeal.mem_toAddSubgroup, TwoSidedIdeal.mem_toAddSubgroup,
      ← TwoSidedIdeal.mem_toNonUnitalSubring, ← TwoSidedIdeal.mem_toNonUnitalSubring]
    exact ⟨hI.1 hxS, hI.2 hxS⟩

/-- Minimality of the `(p + 1)`-element two-sided ideal cover: whenever an order-$p^2$ ring with
$R^+ = \langle a, b \rangle \simeq \mathbb{Z}_p \times \mathbb{Z}_p$ is coverable by proper
two-sided ideals, its two-sided, left, right, and subring covering numbers all equal `p + 1`. -/
theorem twoSidedIdealCoveringNumber_eq_of_isCoverable (hp : p.Prime) {a b : R}
    (hgen : AddSubgroup.closure ({a, b} : Set R) = ⊤)
    (hiso : Nonempty (R ≃+ ZMod p × ZMod p))
    (hcov : TwoSidedIdeal.IsCoverable R) :
    TwoSidedIdeal.coveringNumber R = (p + 1 : ℕ) ∧
      NonUnitalSubring.leftIdealCoveringNumber R = (p + 1 : ℕ) ∧
      NonUnitalSubring.rightIdealCoveringNumber R = (p + 1 : ℕ) ∧
      NonUnitalSubring.coveringNumber R = (p + 1 : ℕ) := by
  have : Fact p.Prime := ⟨hp⟩
  have hlr := (isTwoSidedIdealCoverable_iff_orderPSquareSubgroup hp hgen hiso).mp hcov
  have hpc := TwoSidedIdeal.isProperCover_iff.mp
    (isProperTwoSidedIdealCover_orderPSquareTwoSidedIdeal hp hgen hiso hlr)
  have hle : TwoSidedIdeal.coveringNumber R ≤ (p + 1 : ℕ) :=
    TwoSidedIdeal.coveringNumber_le_of_cover (orderPSquareTwoSidedIdeal p a b hlr)
      (fun i ↦ hpc.1 i (Finset.mem_univ i)) (by simpa using hpc.2)
  obtain ⟨e₀⟩ := hiso
  have hadd : AddSubgroup.coveringNumber R = (p + 1 : ℕ) := by
    rw [e₀.addSubgroupCoveringNumber_eq, AddSubgroup.coveringNumber_zmod_prod_zmod p]
  obtain ⟨hc1, hc2, hc3, hc4, hc5⟩ := coveringNumber_chain_inequalities R
  rw [hadd] at hc1
  exact ⟨le_antisymm hle (hc1.trans (hc2.trans hc4)),
    le_antisymm (hc4.trans hle) (hc1.trans hc2),
    le_antisymm (hc5.trans hle) (hc1.trans hc3),
    le_antisymm (hc2.trans (hc4.trans hle)) hc1⟩

end OrderPSquareRing

/-! ### Covering numbers of the four infinite prime-indexed families $R_1, R_2, R_3, R_4$ -/

private lemma closure_pair_eq_top_of_zsmul {A : Type*} [AddCommGroup A] {a b : A}
    (h : ∀ u : A, ∃ m n : ℤ, u = m • a + n • b) :
    AddSubgroup.closure ({a, b} : Set A) = ⊤ := by
  rw [eq_top_iff]
  intro u _
  obtain ⟨m, n, rfl⟩ := h u
  exact AddSubgroup.add_mem _
    (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (by simp)) _)
    (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (by simp)) _)

/-- The additive generators `r1GenA p` and `r1GenB p` generate the additive group of `RingR1 p`. -/
theorem closure_r1GenA_r1GenB (p : ℕ) :
    AddSubgroup.closure ({r1GenA p, r1GenB p} : Set (RingR1 p)) = ⊤ :=
  closure_pair_eq_top_of_zsmul fun u ↦ ⟨_, _, u.eq_zsmul_gen⟩

/-- The additive generators `r2GenA p` and `r2GenB p` generate the additive group of `RingR2 p`. -/
theorem closure_r2GenA_r2GenB (p : ℕ) :
    AddSubgroup.closure ({r2GenA p, r2GenB p} : Set (RingR2 p)) = ⊤ :=
  closure_pair_eq_top_of_zsmul fun u ↦ ⟨_, _, u.eq_zsmul_gen⟩

/-- The additive generators `r3GenA p` and `r3GenB p` generate the additive group of `RingR3 p`. -/
theorem closure_r3GenA_r3GenB (p : ℕ) :
    AddSubgroup.closure ({r3GenA p, r3GenB p} : Set (RingR3 p)) = ⊤ :=
  closure_pair_eq_top_of_zsmul fun u ↦ ⟨_, _, u.eq_zsmul_gen⟩

/-- For prime `p`, the additive subgroup covering number of `RingR1 p` is `p + 1`. -/
theorem addSubgroupCoveringNumber_ringR1 {p : ℕ} (hp : p.Prime) :
    AddSubgroup.coveringNumber (RingR1 p) = (p + 1 : ℕ) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [(ringR1AddEquiv p).addSubgroupCoveringNumber_eq, AddSubgroup.coveringNumber_zmod_prod_zmod p]

private lemma isTwoSidedIdealCoverable_ringR1 {p : ℕ} (hp : p.Prime) :
    TwoSidedIdeal.IsCoverable (RingR1 p) :=
  (isTwoSidedIdealCoverable_iff_orderPSquareSubgroup hp (closure_r1GenA_r1GenB p)
    ⟨ringR1AddEquiv p⟩).mpr fun i r x _ ↦ by
      rw [RingR1.mul_eq_zero, RingR1.mul_eq_zero]
      exact ⟨(orderPSquareSubgroup p (r1GenA p) (r1GenB p) i).zero_mem,
        (orderPSquareSubgroup p (r1GenA p) (r1GenB p) i).zero_mem⟩

/-- For prime `p`, the non-unital subring covering number of `RingR1 p` is `p + 1`. -/
theorem coveringNumber_ringR1 {p : ℕ} (hp : p.Prime) :
    NonUnitalSubring.coveringNumber (RingR1 p) = (p + 1 : ℕ) :=
  (twoSidedIdealCoveringNumber_eq_of_isCoverable hp (closure_r1GenA_r1GenB p)
    ⟨ringR1AddEquiv p⟩ (isTwoSidedIdealCoverable_ringR1 hp)).2.2.2

/-- For prime `p`, the left ideal covering number of `RingR1 p` is `p + 1`. -/
theorem leftIdealCoveringNumber_ringR1 {p : ℕ} (hp : p.Prime) :
    NonUnitalSubring.leftIdealCoveringNumber (RingR1 p) = (p + 1 : ℕ) :=
  (twoSidedIdealCoveringNumber_eq_of_isCoverable hp (closure_r1GenA_r1GenB p)
    ⟨ringR1AddEquiv p⟩ (isTwoSidedIdealCoverable_ringR1 hp)).2.1

/-- For prime `p`, the right ideal covering number of `RingR1 p` is `p + 1`. -/
theorem rightIdealCoveringNumber_ringR1 {p : ℕ} (hp : p.Prime) :
    NonUnitalSubring.rightIdealCoveringNumber (RingR1 p) = (p + 1 : ℕ) :=
  (twoSidedIdealCoveringNumber_eq_of_isCoverable hp (closure_r1GenA_r1GenB p)
    ⟨ringR1AddEquiv p⟩ (isTwoSidedIdealCoverable_ringR1 hp)).2.2.1

/-- For prime `p`, the two-sided ideal covering number of `RingR1 p` is `p + 1`. -/
theorem twoSidedIdealCoveringNumber_ringR1 {p : ℕ} (hp : p.Prime) :
    TwoSidedIdeal.coveringNumber (RingR1 p) = (p + 1 : ℕ) :=
  (twoSidedIdealCoveringNumber_eq_of_isCoverable hp (closure_r1GenA_r1GenB p)
    ⟨ringR1AddEquiv p⟩ (isTwoSidedIdealCoverable_ringR1 hp)).1

/-- All five covering numbers of `RingR1 p` equal `p + 1` for every prime `p`. -/
theorem idealCoveringNumbers_ringR1 {p : ℕ} (hp : p.Prime) :
    AddSubgroup.coveringNumber (RingR1 p) = (p + 1 : ℕ) ∧
      NonUnitalSubring.coveringNumber (RingR1 p) = (p + 1 : ℕ) ∧
      NonUnitalSubring.leftIdealCoveringNumber (RingR1 p) = (p + 1 : ℕ) ∧
      NonUnitalSubring.rightIdealCoveringNumber (RingR1 p) = (p + 1 : ℕ) ∧
      TwoSidedIdeal.coveringNumber (RingR1 p) = (p + 1 : ℕ) :=
  ⟨addSubgroupCoveringNumber_ringR1 hp, coveringNumber_ringR1 hp,
    leftIdealCoveringNumber_ringR1 hp, rightIdealCoveringNumber_ringR1 hp,
    twoSidedIdealCoveringNumber_ringR1 hp⟩

private lemma ringR2_mul_eq_zsmul {p : ℕ} (r x : RingR2 p) :
    r * x = (ZMod.cast (r.x + r.y) : ℤ) • x := by
  ext <;> simp

private lemma isLeftIdealCoverable_ringR2 {p : ℕ} (hp : p.Prime) :
    NonUnitalSubring.IsLeftIdealCoverable (RingR2 p) :=
  (isLeftIdealCoverable_iff_orderPSquareSubgroup hp (closure_r2GenA_r2GenB p)
    ⟨ringR2AddEquiv p⟩).mpr fun i r x hx ↦ by
      rw [ringR2_mul_eq_zsmul]
      exact (orderPSquareSubgroup p (r2GenA p) (r2GenB p) i).zsmul_mem hx _

/-- For prime `p`, the additive subgroup covering number of `RingR2 p` is `p + 1`. -/
theorem addSubgroupCoveringNumber_ringR2 {p : ℕ} (hp : p.Prime) :
    AddSubgroup.coveringNumber (RingR2 p) = (p + 1 : ℕ) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [(ringR2AddEquiv p).addSubgroupCoveringNumber_eq, AddSubgroup.coveringNumber_zmod_prod_zmod p]

/-- For prime `p`, the left ideal covering number of `RingR2 p` is `p + 1`. -/
theorem leftIdealCoveringNumber_ringR2 {p : ℕ} (hp : p.Prime) :
    NonUnitalSubring.leftIdealCoveringNumber (RingR2 p) = (p + 1 : ℕ) :=
  (leftIdealCoveringNumber_eq_of_isLeftIdealCoverable hp (closure_r2GenA_r2GenB p)
    ⟨ringR2AddEquiv p⟩ (isLeftIdealCoverable_ringR2 hp)).1

/-- For prime `p`, the non-unital subring covering number of `RingR2 p` is `p + 1`. -/
theorem coveringNumber_ringR2 {p : ℕ} (hp : p.Prime) :
    NonUnitalSubring.coveringNumber (RingR2 p) = (p + 1 : ℕ) :=
  (leftIdealCoveringNumber_eq_of_isLeftIdealCoverable hp (closure_r2GenA_r2GenB p)
    ⟨ringR2AddEquiv p⟩ (isLeftIdealCoverable_ringR2 hp)).2

/-- In `RingR2 p` for prime `p`, the cyclic subgroup
`orderPSquareSubgroup p (r2GenA p) (r2GenB p) 0` ($I_0 = \langle a \rangle$) is not closed under
right multiplication because $a \in \langle a \rangle$ while $ab = b \notin \langle a \rangle$. -/
theorem not_rightMul_mem_orderPSquareSubgroup_zero_ringR2 {p : ℕ} (hp : p.Prime) :
    ¬ ∀ r : RingR2 p, ∀ x ∈ orderPSquareSubgroup p (r2GenA p) (r2GenB p) 0,
        x * r ∈ orderPSquareSubgroup p (r2GenA p) (r2GenB p) 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  intro h
  have ha : r2GenA p ∈ orderPSquareSubgroup p (r2GenA p) (r2GenB p) 0 := by
    rw [orderPSquareSubgroup_zero]
    exact AddSubgroup.mem_zmultiples (r2GenA p)
  have hab := h (r2GenB p) (r2GenA p) ha
  rw [r2GenA_mul_r2GenB, orderPSquareSubgroup_zero, AddSubgroup.mem_zmultiples_iff] at hab
  obtain ⟨k, hk⟩ := hab
  have hy := congrArg RingR2.y hk
  simp only [RingR2.zsmul_y, r2GenA_y, smul_zero, r2GenB_y] at hy
  exact zero_ne_one hy

/-- For prime `p`, the right ideal covering number of `RingR2 p` is `⊤`. -/
theorem rightIdealCoveringNumber_ringR2 {p : ℕ} (hp : p.Prime) :
    NonUnitalSubring.rightIdealCoveringNumber (RingR2 p) = ⊤ := by
  rw [NonUnitalSubring.rightIdealCoveringNumber_eq_top_iff,
    isRightIdealCoverable_iff_orderPSquareSubgroup hp (closure_r2GenA_r2GenB p) ⟨ringR2AddEquiv p⟩]
  intro hall
  exact not_rightMul_mem_orderPSquareSubgroup_zero_ringR2 hp (hall 0)

/-- For prime `p`, the two-sided ideal covering number of `RingR2 p` is `⊤`. -/
theorem twoSidedIdealCoveringNumber_ringR2 {p : ℕ} (hp : p.Prime) :
    TwoSidedIdeal.coveringNumber (RingR2 p) = ⊤ :=
  top_unique <| rightIdealCoveringNumber_ringR2 hp ▸
    NonUnitalSubring.rightIdealCoveringNumber_le_twoSidedIdealCoveringNumber (RingR2 p)

/-- Complete covering-number profile of `RingR2 p` for prime `p`. -/
theorem idealCoveringNumbers_ringR2 {p : ℕ} (hp : p.Prime) :
    AddSubgroup.coveringNumber (RingR2 p) = (p + 1 : ℕ) ∧
      NonUnitalSubring.coveringNumber (RingR2 p) = (p + 1 : ℕ) ∧
      NonUnitalSubring.leftIdealCoveringNumber (RingR2 p) = (p + 1 : ℕ) ∧
      NonUnitalSubring.rightIdealCoveringNumber (RingR2 p) = ⊤ ∧
      TwoSidedIdeal.coveringNumber (RingR2 p) = ⊤ :=
  ⟨addSubgroupCoveringNumber_ringR2 hp, coveringNumber_ringR2 hp,
    leftIdealCoveringNumber_ringR2 hp, rightIdealCoveringNumber_ringR2 hp,
    twoSidedIdealCoveringNumber_ringR2 hp⟩

private lemma ringR3_mul_eq_zsmul {p : ℕ} (x r : RingR3 p) :
    x * r = (ZMod.cast (r.x + r.y) : ℤ) • x := by
  ext <;> simp [mul_comm]

private lemma isRightIdealCoverable_ringR3 {p : ℕ} (hp : p.Prime) :
    NonUnitalSubring.IsRightIdealCoverable (RingR3 p) :=
  (isRightIdealCoverable_iff_orderPSquareSubgroup hp (closure_r3GenA_r3GenB p)
    ⟨ringR3AddEquiv p⟩).mpr fun i r x hx ↦ by
      rw [ringR3_mul_eq_zsmul]
      exact (orderPSquareSubgroup p (r3GenA p) (r3GenB p) i).zsmul_mem hx _

/-- For prime `p`, the additive subgroup covering number of `RingR3 p` is `p + 1`. -/
theorem addSubgroupCoveringNumber_ringR3 {p : ℕ} (hp : p.Prime) :
    AddSubgroup.coveringNumber (RingR3 p) = (p + 1 : ℕ) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [(ringR3AddEquiv p).addSubgroupCoveringNumber_eq, AddSubgroup.coveringNumber_zmod_prod_zmod p]

/-- For prime `p`, the right ideal covering number of `RingR3 p` is `p + 1`. -/
theorem rightIdealCoveringNumber_ringR3 {p : ℕ} (hp : p.Prime) :
    NonUnitalSubring.rightIdealCoveringNumber (RingR3 p) = (p + 1 : ℕ) :=
  (rightIdealCoveringNumber_eq_of_isRightIdealCoverable hp (closure_r3GenA_r3GenB p)
    ⟨ringR3AddEquiv p⟩ (isRightIdealCoverable_ringR3 hp)).1

/-- For prime `p`, the non-unital subring covering number of `RingR3 p` is `p + 1`. -/
theorem coveringNumber_ringR3 {p : ℕ} (hp : p.Prime) :
    NonUnitalSubring.coveringNumber (RingR3 p) = (p + 1 : ℕ) :=
  (rightIdealCoveringNumber_eq_of_isRightIdealCoverable hp (closure_r3GenA_r3GenB p)
    ⟨ringR3AddEquiv p⟩ (isRightIdealCoverable_ringR3 hp)).2

/-- In `RingR3 p` for prime `p`, the cyclic subgroup
`orderPSquareSubgroup p (r3GenA p) (r3GenB p) 0` ($I_0 = \langle a \rangle$) is not closed under
left multiplication because $a \in \langle a \rangle$ while $ba = b \notin \langle a \rangle$. -/
theorem not_leftMul_mem_orderPSquareSubgroup_zero_ringR3 {p : ℕ} (hp : p.Prime) :
    ¬ ∀ r : RingR3 p, ∀ x ∈ orderPSquareSubgroup p (r3GenA p) (r3GenB p) 0,
        r * x ∈ orderPSquareSubgroup p (r3GenA p) (r3GenB p) 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  intro h
  have ha : r3GenA p ∈ orderPSquareSubgroup p (r3GenA p) (r3GenB p) 0 := by
    rw [orderPSquareSubgroup_zero]
    exact AddSubgroup.mem_zmultiples (r3GenA p)
  have hba := h (r3GenB p) (r3GenA p) ha
  rw [r3GenB_mul_r3GenA, orderPSquareSubgroup_zero, AddSubgroup.mem_zmultiples_iff] at hba
  obtain ⟨k, hk⟩ := hba
  have hy := congrArg RingR3.y hk
  simp only [RingR3.zsmul_y, r3GenA_y, smul_zero, r3GenB_y] at hy
  exact zero_ne_one hy

/-- For prime `p`, the left ideal covering number of `RingR3 p` is `⊤`. -/
theorem leftIdealCoveringNumber_ringR3 {p : ℕ} (hp : p.Prime) :
    NonUnitalSubring.leftIdealCoveringNumber (RingR3 p) = ⊤ := by
  rw [NonUnitalSubring.leftIdealCoveringNumber_eq_top_iff,
    isLeftIdealCoverable_iff_orderPSquareSubgroup hp (closure_r3GenA_r3GenB p) ⟨ringR3AddEquiv p⟩]
  intro hall
  exact not_leftMul_mem_orderPSquareSubgroup_zero_ringR3 hp (hall 0)

/-- For prime `p`, the two-sided ideal covering number of `RingR3 p` is `⊤`. -/
theorem twoSidedIdealCoveringNumber_ringR3 {p : ℕ} (hp : p.Prime) :
    TwoSidedIdeal.coveringNumber (RingR3 p) = ⊤ :=
  top_unique <| leftIdealCoveringNumber_ringR3 hp ▸
    NonUnitalSubring.leftIdealCoveringNumber_le_twoSidedIdealCoveringNumber (RingR3 p)

/-- Complete covering-number profile of `RingR3 p` for prime `p`. -/
theorem idealCoveringNumbers_ringR3 {p : ℕ} (hp : p.Prime) :
    AddSubgroup.coveringNumber (RingR3 p) = (p + 1 : ℕ) ∧
      NonUnitalSubring.coveringNumber (RingR3 p) = (p + 1 : ℕ) ∧
      NonUnitalSubring.leftIdealCoveringNumber (RingR3 p) = ⊤ ∧
      NonUnitalSubring.rightIdealCoveringNumber (RingR3 p) = (p + 1 : ℕ) ∧
      TwoSidedIdeal.coveringNumber (RingR3 p) = ⊤ :=
  ⟨addSubgroupCoveringNumber_ringR3 hp, coveringNumber_ringR3 hp,
    leftIdealCoveringNumber_ringR3 hp, rightIdealCoveringNumber_ringR3 hp,
    twoSidedIdealCoveringNumber_ringR3 hp⟩

private lemma natCast_succ_le_addSubgroupCoveringNumber_ringR4 {p : ℕ} (hp : p.Prime) :
    ((p + 1 : ℕ) : ℕ∞) ≤ AddSubgroup.coveringNumber (RingR4 p) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  exact (IsAddPGroup.of_card (natCard_ringR4 p)).natCast_succ_le_coveringNumber hp

private lemma leftIdealCoveringNumber_ringR4_le {p : ℕ} (hp : p.Prime) :
    NonUnitalSubring.leftIdealCoveringNumber (RingR4 p) ≤ (p + 1 : ℕ) := by
  calc NonUnitalSubring.leftIdealCoveringNumber (RingR4 p)
    _ ≤ NonUnitalSubring.leftIdealCoveringNumber (RingR4 p ⧸ idealJl p) :=
        (NonUnitalSubring.coveringNumbers_le_quotient (idealJl p)).2.1
    _ = NonUnitalSubring.leftIdealCoveringNumber (RingR2 p) :=
        (quotientIdealJlEquivR2 p).leftIdealCoveringNumber_eq
    _ = (p + 1 : ℕ) := leftIdealCoveringNumber_ringR2 hp

/-- For prime `p`, the left ideal covering number of `RingR4 p` is `p + 1`, proved by pulling back
the `(p + 1)`-element left-ideal cover of `RingR4 p ⧸ idealJl p ≃+* RingR2 p` against the additive
$p$-group lower bound `p + 1 ≤ AddSubgroup.coveringNumber (RingR4 p)`. -/
theorem leftIdealCoveringNumber_ringR4 {p : ℕ} (hp : p.Prime) :
    NonUnitalSubring.leftIdealCoveringNumber (RingR4 p) = (p + 1 : ℕ) :=
  le_antisymm (leftIdealCoveringNumber_ringR4_le hp)
    ((natCast_succ_le_addSubgroupCoveringNumber_ringR4 hp).trans
      ((NonUnitalSubring.addSubgroupCoveringNumber_le_coveringNumber (RingR4 p)).trans
        (NonUnitalSubring.coveringNumber_le_leftIdealCoveringNumber (RingR4 p))))

/-- For prime `p`, the right ideal covering number of `RingR4 p` is `p + 1`, proved by pulling back
the `(p + 1)`-element right-ideal cover of `RingR4 p ⧸ idealJr p ≃+* RingR3 p` against the additive
$p$-group lower bound. -/
theorem rightIdealCoveringNumber_ringR4 {p : ℕ} (hp : p.Prime) :
    NonUnitalSubring.rightIdealCoveringNumber (RingR4 p) = (p + 1 : ℕ) := by
  refine le_antisymm ?_
    ((natCast_succ_le_addSubgroupCoveringNumber_ringR4 hp).trans
      ((NonUnitalSubring.addSubgroupCoveringNumber_le_coveringNumber (RingR4 p)).trans
        (NonUnitalSubring.coveringNumber_le_rightIdealCoveringNumber (RingR4 p))))
  calc NonUnitalSubring.rightIdealCoveringNumber (RingR4 p)
    _ ≤ NonUnitalSubring.rightIdealCoveringNumber (RingR4 p ⧸ idealJr p) :=
        (NonUnitalSubring.coveringNumbers_le_quotient (idealJr p)).2.2.1
    _ = NonUnitalSubring.rightIdealCoveringNumber (RingR3 p) :=
        (quotientIdealJrEquivR3 p).rightIdealCoveringNumber_eq
    _ = (p + 1 : ℕ) := rightIdealCoveringNumber_ringR3 hp

/-- For prime `p`, the non-unital subring covering number of `RingR4 p` is `p + 1`. -/
theorem coveringNumber_ringR4 {p : ℕ} (hp : p.Prime) :
    NonUnitalSubring.coveringNumber (RingR4 p) = (p + 1 : ℕ) :=
  le_antisymm
    ((NonUnitalSubring.coveringNumber_le_leftIdealCoveringNumber (RingR4 p)).trans
      (leftIdealCoveringNumber_ringR4_le hp))
    ((natCast_succ_le_addSubgroupCoveringNumber_ringR4 hp).trans
      (NonUnitalSubring.addSubgroupCoveringNumber_le_coveringNumber (RingR4 p)))

/-- For prime `p`, the additive subgroup covering number of `RingR4 p` is `p + 1`. -/
theorem addSubgroupCoveringNumber_ringR4 {p : ℕ} (hp : p.Prime) :
    AddSubgroup.coveringNumber (RingR4 p) = (p + 1 : ℕ) :=
  le_antisymm
    ((NonUnitalSubring.addSubgroupCoveringNumber_le_coveringNumber (RingR4 p)).trans
      ((NonUnitalSubring.coveringNumber_le_leftIdealCoveringNumber (RingR4 p)).trans
        (leftIdealCoveringNumber_ringR4_le hp)))
    (natCast_succ_le_addSubgroupCoveringNumber_ringR4 hp)

/-- For every `p : ℕ`, `RingR4 p` admits no cover by proper two-sided ideals (`coveringNumber = ⊤`)
because any two-sided ideal containing `r4GenA p` equals the whole ring. -/
theorem twoSidedIdealCoveringNumber_ringR4 (p : ℕ) :
    TwoSidedIdeal.coveringNumber (RingR4 p) = ⊤ := by
  rw [TwoSidedIdeal.coveringNumber_eq_top_iff, TwoSidedIdeal.isCoverable_iff]
  rintro ⟨n, J, hproper, hcov⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ (r4GenA p))
  exact hproper i (twoSidedIdeal_eq_top_of_r4GenA_mem hi)

/-- Complete covering-number profile of `RingR4 p` for prime `p`. -/
theorem idealCoveringNumbers_ringR4 {p : ℕ} (hp : p.Prime) :
    AddSubgroup.coveringNumber (RingR4 p) = (p + 1 : ℕ) ∧
      NonUnitalSubring.coveringNumber (RingR4 p) = (p + 1 : ℕ) ∧
      NonUnitalSubring.leftIdealCoveringNumber (RingR4 p) = (p + 1 : ℕ) ∧
      NonUnitalSubring.rightIdealCoveringNumber (RingR4 p) = (p + 1 : ℕ) ∧
      TwoSidedIdeal.coveringNumber (RingR4 p) = ⊤ :=
  ⟨addSubgroupCoveringNumber_ringR4 hp, coveringNumber_ringR4 hp,
    leftIdealCoveringNumber_ringR4 hp, rightIdealCoveringNumber_ringR4 hp,
    twoSidedIdealCoveringNumber_ringR4 p⟩

/-- Combined ideal covering numbers of the four concrete prime-indexed families `RingR1 p`,
`RingR2 p`, `RingR3 p`, and `RingR4 p` for any prime `p`. -/
theorem idealCoveringNumbers_ringFamilies {p : ℕ} (hp : p.Prime) :
    (NonUnitalSubring.leftIdealCoveringNumber (RingR1 p) = (p + 1 : ℕ) ∧
      NonUnitalSubring.rightIdealCoveringNumber (RingR1 p) = (p + 1 : ℕ) ∧
      TwoSidedIdeal.coveringNumber (RingR1 p) = (p + 1 : ℕ)) ∧
    (NonUnitalSubring.leftIdealCoveringNumber (RingR2 p) = (p + 1 : ℕ) ∧
      NonUnitalSubring.rightIdealCoveringNumber (RingR2 p) = ⊤ ∧
      TwoSidedIdeal.coveringNumber (RingR2 p) = ⊤) ∧
    (NonUnitalSubring.rightIdealCoveringNumber (RingR3 p) = (p + 1 : ℕ) ∧
      NonUnitalSubring.leftIdealCoveringNumber (RingR3 p) = ⊤ ∧
      TwoSidedIdeal.coveringNumber (RingR3 p) = ⊤) ∧
    (NonUnitalSubring.leftIdealCoveringNumber (RingR4 p) = (p + 1 : ℕ) ∧
      NonUnitalSubring.rightIdealCoveringNumber (RingR4 p) = (p + 1 : ℕ) ∧
      TwoSidedIdeal.coveringNumber (RingR4 p) = ⊤) :=
  ⟨⟨leftIdealCoveringNumber_ringR1 hp, rightIdealCoveringNumber_ringR1 hp,
      twoSidedIdealCoveringNumber_ringR1 hp⟩,
    ⟨leftIdealCoveringNumber_ringR2 hp, rightIdealCoveringNumber_ringR2 hp,
      twoSidedIdealCoveringNumber_ringR2 hp⟩,
    ⟨rightIdealCoveringNumber_ringR3 hp, leftIdealCoveringNumber_ringR3 hp,
      twoSidedIdealCoveringNumber_ringR3 hp⟩,
    ⟨leftIdealCoveringNumber_ringR4 hp, rightIdealCoveringNumber_ringR4 hp,
      twoSidedIdealCoveringNumber_ringR4 p⟩⟩

/-- For every prime `p`, there exist four associative non-unital rings `R₁, R₂, R₃, R₄` realizing
the four combinations of left, right, and two-sided ideal covering numbers in `{p + 1, ⊤}`:
1. $\eta_\ell(R_1) = \eta_r(R_1) = \eta(R_1) = p + 1$;
2. $\eta_\ell(R_2) = p + 1$ and $\eta_r(R_2) = \eta(R_2) = \top$;
3. $\eta_r(R_3) = p + 1$ and $\eta_\ell(R_3) = \eta(R_3) = \top$;
4. $\eta_\ell(R_4) = \eta_r(R_4) = p + 1$ and $\eta(R_4) = \top$. -/
theorem exists_rings_idealCoveringNumbers {p : ℕ} (hp : p.Prime) :
    ∃ (R₁ R₂ R₃ R₄ : Type) (_ : NonUnitalRing R₁) (_ : NonUnitalRing R₂)
      (_ : NonUnitalRing R₃) (_ : NonUnitalRing R₄),
      (NonUnitalSubring.leftIdealCoveringNumber R₁ = (p + 1 : ℕ) ∧
        NonUnitalSubring.rightIdealCoveringNumber R₁ = (p + 1 : ℕ) ∧
        TwoSidedIdeal.coveringNumber R₁ = (p + 1 : ℕ)) ∧
      (NonUnitalSubring.leftIdealCoveringNumber R₂ = (p + 1 : ℕ) ∧
        NonUnitalSubring.rightIdealCoveringNumber R₂ = ⊤ ∧
        TwoSidedIdeal.coveringNumber R₂ = ⊤) ∧
      (NonUnitalSubring.rightIdealCoveringNumber R₃ = (p + 1 : ℕ) ∧
        NonUnitalSubring.leftIdealCoveringNumber R₃ = ⊤ ∧
        TwoSidedIdeal.coveringNumber R₃ = ⊤) ∧
      (NonUnitalSubring.leftIdealCoveringNumber R₄ = (p + 1 : ℕ) ∧
        NonUnitalSubring.rightIdealCoveringNumber R₄ = (p + 1 : ℕ) ∧
        TwoSidedIdeal.coveringNumber R₄ = ⊤) :=
  ⟨RingR1 p, RingR2 p, RingR3 p, RingR4 p, inferInstance, inferInstance, inferInstance,
    inferInstance, idealCoveringNumbers_ringFamilies hp⟩

/-! ### Covering numbers of the four-element matrix subrings $X$, $Y$, and $Z$ -/

/-- The additive subgroup covering number of `subringX` is `3`. -/
@[simp]
theorem addSubgroupCoveringNumber_subringX :
    AddSubgroup.coveringNumber subringX = 3 := by
  rw [subringXEquivR1.toAddEquiv.addSubgroupCoveringNumber_eq,
    addSubgroupCoveringNumber_ringR1 Nat.prime_two]
  rfl

/-- The non-unital subring covering number of `subringX` is `3`. -/
@[simp]
theorem coveringNumber_subringX :
    NonUnitalSubring.coveringNumber subringX = 3 := by
  rw [subringXEquivR1.nonUnitalSubringCoveringNumber_eq, coveringNumber_ringR1 Nat.prime_two]
  rfl

/-- The left ideal covering number of `subringX` is `3`. -/
@[simp]
theorem leftIdealCoveringNumber_subringX :
    NonUnitalSubring.leftIdealCoveringNumber subringX = 3 := by
  rw [subringXEquivR1.leftIdealCoveringNumber_eq, leftIdealCoveringNumber_ringR1 Nat.prime_two]
  rfl

/-- The right ideal covering number of `subringX` is `3`. -/
@[simp]
theorem rightIdealCoveringNumber_subringX :
    NonUnitalSubring.rightIdealCoveringNumber subringX = 3 := by
  rw [subringXEquivR1.rightIdealCoveringNumber_eq, rightIdealCoveringNumber_ringR1 Nat.prime_two]
  rfl

/-- The two-sided ideal covering number of `subringX` is `3`. -/
@[simp]
theorem twoSidedIdealCoveringNumber_subringX :
    TwoSidedIdeal.coveringNumber subringX = 3 := by
  rw [subringXEquivR1.twoSidedIdealCoveringNumber_eq,
    twoSidedIdealCoveringNumber_ringR1 Nat.prime_two]
  rfl

/-- All five covering numbers of `subringX` equal `3`. -/
theorem coveringNumbers_subringX :
    AddSubgroup.coveringNumber subringX = 3 ∧
      NonUnitalSubring.coveringNumber subringX = 3 ∧
      NonUnitalSubring.leftIdealCoveringNumber subringX = 3 ∧
      NonUnitalSubring.rightIdealCoveringNumber subringX = 3 ∧
      TwoSidedIdeal.coveringNumber subringX = 3 :=
  ⟨addSubgroupCoveringNumber_subringX, coveringNumber_subringX, leftIdealCoveringNumber_subringX,
    rightIdealCoveringNumber_subringX, twoSidedIdealCoveringNumber_subringX⟩

/-- The additive subgroup covering number of `subringY` is `3`. -/
@[simp]
theorem addSubgroupCoveringNumber_subringY :
    AddSubgroup.coveringNumber subringY = 3 := by
  rw [subringYEquivR2.toAddEquiv.addSubgroupCoveringNumber_eq,
    addSubgroupCoveringNumber_ringR2 Nat.prime_two]
  rfl

/-- The non-unital subring covering number of `subringY` is `3`. -/
@[simp]
theorem coveringNumber_subringY :
    NonUnitalSubring.coveringNumber subringY = 3 := by
  rw [subringYEquivR2.nonUnitalSubringCoveringNumber_eq, coveringNumber_ringR2 Nat.prime_two]
  rfl

/-- The left ideal covering number of `subringY` is `3`. -/
@[simp]
theorem leftIdealCoveringNumber_subringY :
    NonUnitalSubring.leftIdealCoveringNumber subringY = 3 := by
  rw [subringYEquivR2.leftIdealCoveringNumber_eq, leftIdealCoveringNumber_ringR2 Nat.prime_two]
  rfl

/-- The right ideal covering number of `subringY` is `⊤`. -/
@[simp]
theorem rightIdealCoveringNumber_subringY :
    NonUnitalSubring.rightIdealCoveringNumber subringY = ⊤ := by
  rw [subringYEquivR2.rightIdealCoveringNumber_eq, rightIdealCoveringNumber_ringR2 Nat.prime_two]

/-- The two-sided ideal covering number of `subringY` is `⊤`. -/
@[simp]
theorem twoSidedIdealCoveringNumber_subringY :
    TwoSidedIdeal.coveringNumber subringY = ⊤ := by
  rw [subringYEquivR2.twoSidedIdealCoveringNumber_eq,
    twoSidedIdealCoveringNumber_ringR2 Nat.prime_two]

/-- Complete covering-number profile of `subringY`. -/
theorem coveringNumbers_subringY :
    AddSubgroup.coveringNumber subringY = 3 ∧
      NonUnitalSubring.coveringNumber subringY = 3 ∧
      NonUnitalSubring.leftIdealCoveringNumber subringY = 3 ∧
      NonUnitalSubring.rightIdealCoveringNumber subringY = ⊤ ∧
      TwoSidedIdeal.coveringNumber subringY = ⊤ :=
  ⟨addSubgroupCoveringNumber_subringY, coveringNumber_subringY, leftIdealCoveringNumber_subringY,
    rightIdealCoveringNumber_subringY, twoSidedIdealCoveringNumber_subringY⟩

/-- The additive subgroup covering number of `subringZ` is `3`. -/
@[simp]
theorem addSubgroupCoveringNumber_subringZ :
    AddSubgroup.coveringNumber subringZ = 3 := by
  rw [subringZEquivR3.toAddEquiv.addSubgroupCoveringNumber_eq,
    addSubgroupCoveringNumber_ringR3 Nat.prime_two]
  rfl

/-- The non-unital subring covering number of `subringZ` is `3`. -/
@[simp]
theorem coveringNumber_subringZ :
    NonUnitalSubring.coveringNumber subringZ = 3 := by
  rw [subringZEquivR3.nonUnitalSubringCoveringNumber_eq, coveringNumber_ringR3 Nat.prime_two]
  rfl

/-- The left ideal covering number of `subringZ` is `⊤`. -/
@[simp]
theorem leftIdealCoveringNumber_subringZ :
    NonUnitalSubring.leftIdealCoveringNumber subringZ = ⊤ := by
  rw [subringZEquivR3.leftIdealCoveringNumber_eq, leftIdealCoveringNumber_ringR3 Nat.prime_two]

/-- The right ideal covering number of `subringZ` is `3`. -/
@[simp]
theorem rightIdealCoveringNumber_subringZ :
    NonUnitalSubring.rightIdealCoveringNumber subringZ = 3 := by
  rw [subringZEquivR3.rightIdealCoveringNumber_eq, rightIdealCoveringNumber_ringR3 Nat.prime_two]
  rfl

/-- The two-sided ideal covering number of `subringZ` is `⊤`. -/
@[simp]
theorem twoSidedIdealCoveringNumber_subringZ :
    TwoSidedIdeal.coveringNumber subringZ = ⊤ := by
  rw [subringZEquivR3.twoSidedIdealCoveringNumber_eq,
    twoSidedIdealCoveringNumber_ringR3 Nat.prime_two]

/-- Complete covering-number profile of `subringZ`. -/
theorem coveringNumbers_subringZ :
    AddSubgroup.coveringNumber subringZ = 3 ∧
      NonUnitalSubring.coveringNumber subringZ = 3 ∧
      NonUnitalSubring.leftIdealCoveringNumber subringZ = ⊤ ∧
      NonUnitalSubring.rightIdealCoveringNumber subringZ = 3 ∧
      TwoSidedIdeal.coveringNumber subringZ = ⊤ :=
  ⟨addSubgroupCoveringNumber_subringZ, coveringNumber_subringZ, leftIdealCoveringNumber_subringZ,
    rightIdealCoveringNumber_subringZ, twoSidedIdealCoveringNumber_subringZ⟩

end Papers.arxiv_2508_05455
