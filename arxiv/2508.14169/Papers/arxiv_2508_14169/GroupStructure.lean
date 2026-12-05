module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leo Margolis, Taro Sakurai, "Where
   isomorphisms of group algebras fail to lift", arXiv:2508.14169,
   https://arxiv.org/abs/2508.14169v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.OrderOfElement

public import Papers.arxiv_2508_14169.ModelEquiv

/-!
# Group Cardinalities, Subgroup Structure, and Minimal Generators for `arXiv:2508.14169`

Building on the explicit semidirect-product isomorphisms `equivModelG` and `equivModelH` from
`ModelEquiv`, this module establishes exact group cardinalities ($2^{n + m + \ell}$), `IsPGroup 2`
structure, exact element orders of all defining generators, centrality of $x^2, y^2 \in Z(G)$ and
$a^2, b^2 \in Z(H)$, derived subgroups, Frattini subgroups, minimal generating pairs, and Burnside
rank $2$ for `GroupG n m ℓ` and `GroupH n m ℓ`, all proved under standard Lean axioms.

## Main declarations

* `natCard_modelG`, `natCard_modelH`, `natCard_groupG`, `natCard_groupH`: exact group orders
  $|G| = |H| = 2^{n + m + \ell}$ when $1 \le n, m$.
* `isPGroup_two_groupG`, `isPGroup_two_groupH`: `GroupG` and `GroupH` are finite $2$-groups.
* `orderOf_genX`, `orderOf_genY`, `orderOf_genZ`, `orderOf_genA`, `orderOf_genB`, `orderOf_genC`:
  exact element orders of the defining generators.
* `x_sq_mem_center`, `y_sq_mem_center`, `a_sq_mem_center`, `b_sq_mem_center`: centrality of
  $x^2, y^2 \in Z(G)$ and $a^2, b^2 \in Z(H)$.
* `commutator_groupG_eq_zpowers`, `commutator_groupH_eq_zpowers`, `frattini_groupG`,
  `frattini_groupH`, `minimal_generating_pair_groupG`, `minimal_generating_pair_groupH`,
  `rank_groupG`, `rank_groupH`: derived subgroups, Frattini subgroups, minimal generating pairs,
  and Burnside rank $2$.

## Source correspondence

* `mod4.tex` (`arXiv:2508.14169v1`):
  * Section 3 (`lem:x2y2`): `x_sq_mem_center`, `y_sq_mem_center`, `a_sq_mem_center`,
    `b_sq_mem_center`, `commutator_groupG_eq_zpowers`, `commutator_groupH_eq_zpowers`,
    `frattini_groupG`, `frattini_groupH`.
  * Section 4 (`lem:normalGH`, `lem:diff`): `natCard_groupG`, `natCard_groupH`,
    `orderOf_genX`, `orderOf_genY`, `orderOf_genZ`, `orderOf_genA`, `orderOf_genB`,
    `orderOf_genC`, `minimal_generating_pair_groupG`, `minimal_generating_pair_groupH`,
    `rank_groupG`, `rank_groupH`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_14169

section CardAndStructure

/-- Cardinality of `ModelG n m ℓ` is $2^{n + m + \ell}$. -/
theorem natCard_modelG (n m ℓ : ℕ) : Nat.card (ModelG n m ℓ) = 2 ^ (n + m + ℓ) := by
  have he : ModelG n m ℓ ≃ ZMod (2 ^ n) × ZMod (2 ^ m) × ZMod (2 ^ ℓ) :=
    { toFun := fun u ↦ (u.xExp, u.yExp, u.zExp)
      invFun := fun t ↦ ⟨t.1, t.2.1, t.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have : NeZero (2 ^ n) := ⟨pow_ne_zero n (by decide)⟩
  have : NeZero (2 ^ m) := ⟨pow_ne_zero m (by decide)⟩
  have : NeZero (2 ^ ℓ) := ⟨pow_ne_zero ℓ (by decide)⟩
  rw [Nat.card_congr he, Nat.card_prod, Nat.card_prod, Nat.card_zmod, Nat.card_zmod,
    Nat.card_zmod, ← pow_add, ← pow_add, add_assoc]

/-- Cardinality of `ModelH n m ℓ` is $2^{n + m + \ell}$. -/
theorem natCard_modelH (n m ℓ : ℕ) : Nat.card (ModelH n m ℓ) = 2 ^ (n + m + ℓ) := by
  have he : ModelH n m ℓ ≃ ZMod (2 ^ n) × ZMod (2 ^ m) × ZMod (2 ^ ℓ) :=
    { toFun := fun u ↦ (u.aExp, u.bExp, u.cExp)
      invFun := fun t ↦ ⟨t.1, t.2.1, t.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have : NeZero (2 ^ n) := ⟨pow_ne_zero n (by decide)⟩
  have : NeZero (2 ^ m) := ⟨pow_ne_zero m (by decide)⟩
  have : NeZero (2 ^ ℓ) := ⟨pow_ne_zero ℓ (by decide)⟩
  rw [Nat.card_congr he, Nat.card_prod, Nat.card_prod, Nat.card_zmod, Nat.card_zmod,
    Nat.card_zmod, ← pow_add, ← pow_add, add_assoc]

/-- Exact group order $|G(n, m, \ell)| = 2^{n + m + \ell}$ when $1 \le n, m$. -/
theorem natCard_groupG {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    Nat.card (GroupG n m ℓ) = 2 ^ (n + m + ℓ) := by
  let _ := modelGGroup (n := n) (m := m) (ℓ := ℓ) hn hm
  rw [Nat.card_congr (equivModelG (n := n) (m := m) (ℓ := ℓ) hn hm).toEquiv, natCard_modelG]

/-- Exact group order $|H(n, m, \ell)| = 2^{n + m + \ell}$ when $1 \le n, m$. -/
theorem natCard_groupH {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    Nat.card (GroupH n m ℓ) = 2 ^ (n + m + ℓ) := by
  let _ := modelHGroup (n := n) (m := m) (ℓ := ℓ) hn hm
  rw [Nat.card_congr (equivModelH (n := n) (m := m) (ℓ := ℓ) hn hm).toEquiv, natCard_modelH]

/-- `GroupG n m ℓ` is a $2$-group when $1 \le n, m$. -/
theorem isPGroup_two_groupG {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    IsPGroup 2 (GroupG n m ℓ) := by
  have hcard : Nat.card (GroupG n m ℓ) = 2 ^ (n + m + ℓ) := natCard_groupG hn hm
  exact IsPGroup.of_card hcard

/-- `GroupH n m ℓ` is a $2$-group when $1 \le n, m$. -/
theorem isPGroup_two_groupH {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    IsPGroup 2 (GroupH n m ℓ) := by
  have hcard : Nat.card (GroupH n m ℓ) = 2 ^ (n + m + ℓ) := natCard_groupH hn hm
  exact IsPGroup.of_card hcard

private lemma eq_two_of_prime_dvd_two_pow {q k : ℕ} (hq : q.Prime) (hdvd : q ∣ 2 ^ k) :
    q = 2 := by
  rcases (Nat.dvd_prime Nat.prime_two).mp (hq.dvd_of_dvd_pow hdvd) with rfl | rfl
  · exact absurd rfl hq.ne_one
  · rfl

private lemma zmod_two_pow_div_two_ne_zero {k : ℕ} (hk : 1 ≤ k) :
    ((2 ^ k / 2 : ℕ) : ZMod (2 ^ k)) ≠ 0 := by
  intro hx
  have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  have hdiv_eq : 2 ^ k / 2 = 2 ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ, Nat.mul_div_cancel _ (by decide)]
  have hlt : 2 ^ (k - 1) < 2 ^ k := Nat.pow_lt_pow_right (by decide) (by omega)
  have hval := congrArg ZMod.val hx
  rw [hdiv_eq, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, ZMod.val_zero] at hval
  exact Nat.ne_of_gt (pow_pos (by decide) (k - 1)) hval

/-- Exact element order of `genX n m ℓ`: $2^n$. -/
theorem orderOf_genX {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    orderOf (genX n m ℓ) = 2 ^ n := by
  let _ := modelGGroup (n := n) (m := m) (ℓ := ℓ) hn hm
  let he := equivModelG (n := n) (m := m) (ℓ := ℓ) hn hm
  rw [← orderOf_injective he.toMonoidHom he.injective (genX n m ℓ)]
  have hgx : he.toMonoidHom (genX n m ℓ) = (⟨1, 0, 0⟩ : ModelG n m ℓ) := toModelG_genX hn hm
  rw [hgx]
  refine orderOf_eq_of_pow_and_pow_div_prime ?_ ?_
  · rw [pow_modelGX hn hm]
    change _ = (⟨0, 0, 0⟩ : ModelG n m ℓ)
    ext <;> simp
  · intro q hq hdvd hdiv
    obtain rfl := eq_two_of_prime_dvd_two_pow hq hdvd
    rw [pow_modelGX hn hm] at hdiv
    exact zmod_two_pow_div_two_ne_zero hn (congrArg ModelG.xExp hdiv)

/-- Exact element order of `genY n m ℓ`: $2^m$. -/
theorem orderOf_genY {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    orderOf (genY n m ℓ) = 2 ^ m := by
  let _ := modelGGroup (n := n) (m := m) (ℓ := ℓ) hn hm
  let he := equivModelG (n := n) (m := m) (ℓ := ℓ) hn hm
  rw [← orderOf_injective he.toMonoidHom he.injective (genY n m ℓ)]
  have hgy : he.toMonoidHom (genY n m ℓ) = (⟨0, 1, 0⟩ : ModelG n m ℓ) := toModelG_genY hn hm
  rw [hgy]
  refine orderOf_eq_of_pow_and_pow_div_prime ?_ ?_
  · rw [pow_modelGY hn hm]
    change _ = (⟨0, 0, 0⟩ : ModelG n m ℓ)
    ext <;> simp
  · intro q hq hdvd hdiv
    obtain rfl := eq_two_of_prime_dvd_two_pow hq hdvd
    rw [pow_modelGY hn hm] at hdiv
    exact zmod_two_pow_div_two_ne_zero hm (congrArg ModelG.yExp hdiv)

/-- Exact element order of `genZ n m ℓ`: $2^\ell$. -/
theorem orderOf_genZ {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ) :
    orderOf (genZ n m ℓ) = 2 ^ ℓ := by
  let _ := modelGGroup (n := n) (m := m) (ℓ := ℓ) hn hm
  let he := equivModelG (n := n) (m := m) (ℓ := ℓ) hn hm
  rw [← orderOf_injective he.toMonoidHom he.injective (genZ n m ℓ)]
  have hgz : he.toMonoidHom (genZ n m ℓ) = (⟨0, 0, 1⟩ : ModelG n m ℓ) := toModelG_genZ hn hm
  rw [hgz]
  refine orderOf_eq_of_pow_and_pow_div_prime ?_ ?_
  · rw [pow_modelGZ hn hm]
    change _ = (⟨0, 0, 0⟩ : ModelG n m ℓ)
    ext <;> simp
  · intro q hq hdvd hdiv
    obtain rfl := eq_two_of_prime_dvd_two_pow hq hdvd
    rw [pow_modelGZ hn hm] at hdiv
    exact zmod_two_pow_div_two_ne_zero hℓ (congrArg ModelG.zExp hdiv)

/-- Exact element order of `genA n m ℓ`: $2^n$. -/
theorem orderOf_genA {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    orderOf (genA n m ℓ) = 2 ^ n := by
  let _ := modelHGroup (n := n) (m := m) (ℓ := ℓ) hn hm
  let he := equivModelH (n := n) (m := m) (ℓ := ℓ) hn hm
  rw [← orderOf_injective he.toMonoidHom he.injective (genA n m ℓ)]
  have hga : he.toMonoidHom (genA n m ℓ) = (⟨1, 0, 0⟩ : ModelH n m ℓ) := toModelH_genA hn hm
  rw [hga]
  refine orderOf_eq_of_pow_and_pow_div_prime ?_ ?_
  · rw [pow_modelHA hn hm]
    change _ = (⟨0, 0, 0⟩ : ModelH n m ℓ)
    ext <;> simp
  · intro q hq hdvd hdiv
    obtain rfl := eq_two_of_prime_dvd_two_pow hq hdvd
    rw [pow_modelHA hn hm] at hdiv
    exact zmod_two_pow_div_two_ne_zero hn (congrArg ModelH.aExp hdiv)

/-- Exact element order of `genC n m ℓ`: $2^\ell$. -/
theorem orderOf_genC {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ) :
    orderOf (genC n m ℓ) = 2 ^ ℓ := by
  let _ := modelHGroup (n := n) (m := m) (ℓ := ℓ) hn hm
  let he := equivModelH (n := n) (m := m) (ℓ := ℓ) hn hm
  rw [← orderOf_injective he.toMonoidHom he.injective (genC n m ℓ)]
  have hgc : he.toMonoidHom (genC n m ℓ) = (⟨0, 0, 1⟩ : ModelH n m ℓ) := toModelH_genC hn hm
  rw [hgc]
  refine orderOf_eq_of_pow_and_pow_div_prime ?_ ?_
  · rw [pow_modelHC hn hm]
    change _ = (⟨0, 0, 0⟩ : ModelH n m ℓ)
    ext <;> simp
  · intro q hq hdvd hdiv
    obtain rfl := eq_two_of_prime_dvd_two_pow hq hdvd
    rw [pow_modelHC hn hm] at hdiv
    exact zmod_two_pow_div_two_ne_zero hℓ (congrArg ModelH.cExp hdiv)

/-- Exact element order of `genB n m ℓ`: $2^n$ when $1 \le m \le n$. -/
theorem orderOf_genB {n m ℓ : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    orderOf (genB n m ℓ) = 2 ^ n := by
  have hn : 1 ≤ n := le_trans hm hmn
  have hpow : genB n m ℓ ^ (2 ^ m) = genA n m ℓ ^ (2 ^ m) := genB_pow n m ℓ
  have hordA : orderOf (genA n m ℓ) = 2 ^ n := orderOf_genA hn hm
  have hordA_pow : orderOf (genA n m ℓ ^ (2 ^ m)) = 2 ^ (n - m) := by
    rw [orderOf_pow, hordA, Nat.gcd_eq_right (Nat.pow_dvd_pow 2 hmn)]
    exact Nat.pow_div hmn (by decide)
  have hordB_pow : orderOf (genB n m ℓ ^ (2 ^ m)) = 2 ^ (n - m) := by
    rw [hpow, hordA_pow]
  have hbn : genB n m ℓ ^ (2 ^ n) = 1 := by
    have h1 : 2 ^ m * 2 ^ (n - m) = 2 ^ n := by
      rw [← pow_add, Nat.add_sub_cancel' hmn]
    rw [← h1, pow_mul, hpow, ← pow_mul, h1, genA_pow]
  refine orderOf_eq_of_pow_and_pow_div_prime hbn ?_
  intro q hq hdvd heq
  obtain rfl := eq_two_of_prime_dvd_two_pow hq hdvd
  have hdiv_eq : 2 ^ n / 2 = 2 ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ, Nat.mul_div_cancel _ (by decide)]
  rw [hdiv_eq] at heq
  rcases le_or_gt m (n - 1) with hle | hlt
  · have hmul : 2 ^ m * 2 ^ (n - 1 - m) = 2 ^ (n - 1) := by
      rw [← pow_add, Nat.add_sub_cancel' hle]
    have hsub : (genB n m ℓ ^ (2 ^ m)) ^ (2 ^ (n - 1 - m)) = 1 := by
      rw [← pow_mul, hmul, heq]
    have hord_dvd := orderOf_dvd_of_pow_eq_one hsub
    rw [hordB_pow] at hord_dvd
    have := Nat.le_of_dvd (pow_pos (by decide) _) hord_dvd
    have hpow_le : n - m ≤ n - 1 - m := (Nat.pow_le_pow_iff_right (by decide)).mp this
    omega
  · have hm_eq_n : m = n := by omega
    subst hm_eq_n
    let _ := modelHGroup (n := m) (m := m) (ℓ := ℓ) hm hm
    have heqM := congrArg (equivModelH hm hm) heq
    rw [map_pow, map_one, equivModelH_genB hm hm] at heqM
    have hlt2m : 2 ^ (m - 1) < 2 ^ m := Nat.pow_lt_pow_right (by decide) (by omega)
    rw [pow_modelHB_lt hm hm (le_of_lt hlt2m)] at heqM
    simp only [hlt2m, ↓reduceIte] at heqM
    have hb := congrArg ModelH.bExp heqM
    change ((2 ^ (m - 1) : ℕ) : ZMod (2 ^ m)) = 0 at hb
    have hneM : 2 ^ m ≠ 0 := pow_ne_zero m (by decide)
    have : NeZero (2 ^ m) := ⟨hneM⟩
    have hval := congrArg ZMod.val hb
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt2m, ZMod.val_zero] at hval
    exact absurd hval (Nat.ne_of_gt (pow_pos (by decide) _))

/-- Centrality of $x^2 \in Z(G)$ for all $n, m, \ell \in \mathbb{N}$. -/
theorem x_sq_mem_center (n m ℓ : ℕ) : genX n m ℓ ^ 2 ∈ Subgroup.center (GroupG n m ℓ) := by
  rw [Subgroup.mem_center_iff]
  have ⟨_, _, hyxp⟩ := modelG_normal_form_comm (genX n m ℓ) (genY n m ℓ) (genZ n m ℓ)
    (paperComm_genY_genX n m ℓ) (paperComm_genZ_genX n m ℓ) (paperComm_genZ_genY n m ℓ)
  have hxy : Commute (genX n m ℓ ^ 2) (genY n m ℓ) := by
    have h := hyxp 2 1
    simp only [pow_one, even_two, true_or, ↓reduceIte, mul_one] at h
    exact h.symm
  have hxz : Commute (genX n m ℓ ^ 2) (genZ n m ℓ) := by
    have hc : paperConj (genZ n m ℓ) (genX n m ℓ) = (genZ n m ℓ)⁻¹ :=
      paperConj_eq_inv_of_paperComm_eq_inv_sq (paperComm_genZ_genX n m ℓ)
    have hsq := paperConj_sq_eq_self_of_paperConj_eq_inv hc
    rw [paperConj_def] at hsq
    rw [Commute, SemiconjBy]
    calc genX n m ℓ ^ 2 * genZ n m ℓ
        = genX n m ℓ ^ 2 * ((genX n m ℓ ^ 2)⁻¹ * genZ n m ℓ * genX n m ℓ ^ 2) := by rw [hsq]
      _ = genZ n m ℓ * genX n m ℓ ^ 2 := by group
  have hxx : Commute (genX n m ℓ ^ 2) (genX n m ℓ) := Commute.pow_left rfl 2
  have hcl : Subgroup.closure ({genX n m ℓ, genY n m ℓ, genZ n m ℓ} : Set (GroupG n m ℓ)) ≤
      Subgroup.centralizer {genX n m ℓ ^ 2} := by
    rw [Subgroup.closure_le]
    rintro g (rfl | rfl | rfl)
    · exact Subgroup.mem_centralizer_iff.mpr fun _ hh ↦ hh ▸ hxx.eq
    · exact Subgroup.mem_centralizer_iff.mpr fun _ hh ↦ hh ▸ hxy.eq
    · exact Subgroup.mem_centralizer_iff.mpr fun _ hh ↦ hh ▸ hxz.eq
  rw [closure_groupG_eq_top] at hcl
  intro g
  exact (Subgroup.mem_centralizer_iff.mp (hcl (Subgroup.mem_top g)) (genX n m ℓ ^ 2) rfl).symm

/-- Centrality of $y^2 \in Z(G)$ for all $n, m, \ell \in \mathbb{N}$. -/
theorem y_sq_mem_center (n m ℓ : ℕ) : genY n m ℓ ^ 2 ∈ Subgroup.center (GroupG n m ℓ) := by
  rw [Subgroup.mem_center_iff]
  have ⟨_, _, hyxp⟩ := modelG_normal_form_comm (genX n m ℓ) (genY n m ℓ) (genZ n m ℓ)
    (paperComm_genY_genX n m ℓ) (paperComm_genZ_genX n m ℓ) (paperComm_genZ_genY n m ℓ)
  have hyx : Commute (genY n m ℓ ^ 2) (genX n m ℓ) := by
    have h := hyxp 1 2
    simp only [pow_one, even_two, or_true, ↓reduceIte, mul_one] at h
    exact h
  have hyz : Commute (genY n m ℓ ^ 2) (genZ n m ℓ) := by
    have hc : paperConj (genZ n m ℓ) (genY n m ℓ) = (genZ n m ℓ)⁻¹ :=
      paperConj_eq_inv_of_paperComm_eq_inv_sq (paperComm_genZ_genY n m ℓ)
    have hsq := paperConj_sq_eq_self_of_paperConj_eq_inv hc
    rw [paperConj_def] at hsq
    rw [Commute, SemiconjBy]
    calc genY n m ℓ ^ 2 * genZ n m ℓ
        = genY n m ℓ ^ 2 * ((genY n m ℓ ^ 2)⁻¹ * genZ n m ℓ * genY n m ℓ ^ 2) := by rw [hsq]
      _ = genZ n m ℓ * genY n m ℓ ^ 2 := by group
  have hyy : Commute (genY n m ℓ ^ 2) (genY n m ℓ) := Commute.pow_left rfl 2
  have hcl : Subgroup.closure ({genX n m ℓ, genY n m ℓ, genZ n m ℓ} : Set (GroupG n m ℓ)) ≤
      Subgroup.centralizer {genY n m ℓ ^ 2} := by
    rw [Subgroup.closure_le]
    rintro g (rfl | rfl | rfl)
    · exact Subgroup.mem_centralizer_iff.mpr fun _ hh ↦ hh ▸ hyx.eq
    · exact Subgroup.mem_centralizer_iff.mpr fun _ hh ↦ hh ▸ hyy.eq
    · exact Subgroup.mem_centralizer_iff.mpr fun _ hh ↦ hh ▸ hyz.eq
  rw [closure_groupG_eq_top] at hcl
  intro g
  exact (Subgroup.mem_centralizer_iff.mp (hcl (Subgroup.mem_top g)) (genY n m ℓ ^ 2) rfl).symm

/-- Centrality of $a^2 \in Z(H)$ for all $n, m, \ell \in \mathbb{N}$. -/
theorem a_sq_mem_center (n m ℓ : ℕ) : genA n m ℓ ^ 2 ∈ Subgroup.center (GroupH n m ℓ) := by
  rw [Subgroup.mem_center_iff]
  have ⟨_, _, hbap⟩ := modelG_normal_form_comm (genA n m ℓ) (genB n m ℓ) (genC n m ℓ)
    (paperComm_genB_genA n m ℓ) (paperComm_genC_genA n m ℓ) (paperComm_genC_genB n m ℓ)
  have hab : Commute (genA n m ℓ ^ 2) (genB n m ℓ) := by
    have h := hbap 2 1
    simp only [pow_one, even_two, true_or, ↓reduceIte, mul_one] at h
    exact h.symm
  have hac : Commute (genA n m ℓ ^ 2) (genC n m ℓ) := by
    have hc : paperConj (genC n m ℓ) (genA n m ℓ) = (genC n m ℓ)⁻¹ :=
      paperConj_eq_inv_of_paperComm_eq_inv_sq (paperComm_genC_genA n m ℓ)
    have hsq := paperConj_sq_eq_self_of_paperConj_eq_inv hc
    rw [paperConj_def] at hsq
    rw [Commute, SemiconjBy]
    calc genA n m ℓ ^ 2 * genC n m ℓ
        = genA n m ℓ ^ 2 * ((genA n m ℓ ^ 2)⁻¹ * genC n m ℓ * genA n m ℓ ^ 2) := by rw [hsq]
      _ = genC n m ℓ * genA n m ℓ ^ 2 := by group
  have haa : Commute (genA n m ℓ ^ 2) (genA n m ℓ) := Commute.pow_left rfl 2
  have hcl : Subgroup.closure ({genA n m ℓ, genB n m ℓ, genC n m ℓ} : Set (GroupH n m ℓ)) ≤
      Subgroup.centralizer {genA n m ℓ ^ 2} := by
    rw [Subgroup.closure_le]
    rintro g (rfl | rfl | rfl)
    · exact Subgroup.mem_centralizer_iff.mpr fun _ hh ↦ hh ▸ haa.eq
    · exact Subgroup.mem_centralizer_iff.mpr fun _ hh ↦ hh ▸ hab.eq
    · exact Subgroup.mem_centralizer_iff.mpr fun _ hh ↦ hh ▸ hac.eq
  rw [closure_groupH_eq_top] at hcl
  intro g
  exact (Subgroup.mem_centralizer_iff.mp (hcl (Subgroup.mem_top g)) (genA n m ℓ ^ 2) rfl).symm

/-- Centrality of $b^2 \in Z(H)$ for all $n, m, \ell \in \mathbb{N}$. -/
theorem b_sq_mem_center (n m ℓ : ℕ) : genB n m ℓ ^ 2 ∈ Subgroup.center (GroupH n m ℓ) := by
  rw [Subgroup.mem_center_iff]
  have ⟨_, _, hbap⟩ := modelG_normal_form_comm (genA n m ℓ) (genB n m ℓ) (genC n m ℓ)
    (paperComm_genB_genA n m ℓ) (paperComm_genC_genA n m ℓ) (paperComm_genC_genB n m ℓ)
  have hba : Commute (genB n m ℓ ^ 2) (genA n m ℓ) := by
    have h := hbap 1 2
    simp only [pow_one, even_two, or_true, ↓reduceIte, mul_one] at h
    exact h
  have hbc : Commute (genB n m ℓ ^ 2) (genC n m ℓ) := by
    have hc : paperConj (genC n m ℓ) (genB n m ℓ) = (genC n m ℓ)⁻¹ :=
      paperConj_eq_inv_of_paperComm_eq_inv_sq (paperComm_genC_genB n m ℓ)
    have hsq := paperConj_sq_eq_self_of_paperConj_eq_inv hc
    rw [paperConj_def] at hsq
    rw [Commute, SemiconjBy]
    calc genB n m ℓ ^ 2 * genC n m ℓ
        = genB n m ℓ ^ 2 * ((genB n m ℓ ^ 2)⁻¹ * genC n m ℓ * genB n m ℓ ^ 2) := by rw [hsq]
      _ = genC n m ℓ * genB n m ℓ ^ 2 := by group
  have hbb : Commute (genB n m ℓ ^ 2) (genB n m ℓ) := Commute.pow_left rfl 2
  have hcl : Subgroup.closure ({genA n m ℓ, genB n m ℓ, genC n m ℓ} : Set (GroupH n m ℓ)) ≤
      Subgroup.centralizer {genB n m ℓ ^ 2} := by
    rw [Subgroup.closure_le]
    rintro g (rfl | rfl | rfl)
    · exact Subgroup.mem_centralizer_iff.mpr fun _ hh ↦ hh ▸ hba.eq
    · exact Subgroup.mem_centralizer_iff.mpr fun _ hh ↦ hh ▸ hbb.eq
    · exact Subgroup.mem_centralizer_iff.mpr fun _ hh ↦ hh ▸ hbc.eq
  rw [closure_groupH_eq_top] at hcl
  intro g
  exact (Subgroup.mem_centralizer_iff.mp (hcl (Subgroup.mem_top g)) (genB n m ℓ ^ 2) rfl).symm

private lemma commutator_eq_zpowers_of_three_gens {Γ : Type*} [Group Γ] (x y z : Γ)
    (hgen : Subgroup.closure ({x, y, z} : Set Γ) = ⊤)
    (hyx : paperComm y x = z) (hzx : paperComm z x = (z ^ 2)⁻¹)
    (hzy : paperComm z y = (z ^ 2)⁻¹) :
    _root_.commutator Γ = Subgroup.zpowers z := by
  have hz_mem : z ∈ _root_.commutator Γ := by
    rw [← hyx, paperComm_def, _root_.commutator_def]
    have hcomm : y⁻¹ * x⁻¹ * y * x = y⁻¹ * x⁻¹ * (y⁻¹)⁻¹ * (x⁻¹)⁻¹ := by group
    rw [hcomm]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hcx : paperConj z x = z⁻¹ := paperConj_eq_inv_of_paperComm_eq_inv_sq hzx
  have hcy : paperConj z y = z⁻¹ := paperConj_eq_inv_of_paperComm_eq_inv_sq hzy
  have hcx_left : x * z * x⁻¹ = z⁻¹ := by
    have h : paperConj z x⁻¹ = z⁻¹ := paperConj_inv_eq_inv_of_paperConj_eq_inv hcx
    simpa [paperConj_def] using h
  have hcy_left : y * z * y⁻¹ = z⁻¹ := by
    have h : paperConj z y⁻¹ = z⁻¹ := paperConj_inv_eq_inv_of_paperConj_eq_inv hcy
    simpa [paperConj_def] using h
  have hnorm : (Subgroup.zpowers z).Normal := by
    refine ⟨fun n hn g ↦ ?_⟩
    have hcl : Subgroup.closure ({x, y, z} : Set Γ) ≤
        Subgroup.normalizer (Subgroup.zpowers z) := by
      rw [Subgroup.closure_le]
      have hnorm_of_conj : ∀ w : Γ, w * z * w⁻¹ ∈ Subgroup.zpowers z →
          w⁻¹ * z * w ∈ Subgroup.zpowers z → w ∈ Subgroup.normalizer (Subgroup.zpowers z) := by
        intro w hw1 hw2
        rw [Subgroup.mem_normalizer_iff]
        intro u
        constructor
        · rintro ⟨k, rfl⟩
          have hpow : w * z ^ k * w⁻¹ = (w * z * w⁻¹) ^ k := by
            change MulAut.conj w (z ^ k) = (MulAut.conj w z) ^ k
            exact map_zpow (MulAut.conj w) z k
          rw [hpow]
          exact Subgroup.zpow_mem _ hw1 k
        · intro hu
          rcases hu with ⟨k, hk⟩
          have heq : w⁻¹ * (w * u * w⁻¹) * w = (w⁻¹ * z * w) ^ k := by
            rw [← hk]
            exact paperConj_zpow z w k
          have h2 : w⁻¹ * (w * u * w⁻¹) * w ∈ Subgroup.zpowers z := by
            rw [heq]; exact Subgroup.zpow_mem _ hw2 k
          simpa [mul_assoc] using h2
      rintro w (rfl | rfl | rfl)
      · refine hnorm_of_conj w ?_ ?_
        · rw [hcx_left]; exact Subgroup.inv_mem _ (Subgroup.mem_zpowers z)
        · change paperConj z w ∈ Subgroup.zpowers z
          rw [hcx]; exact Subgroup.inv_mem _ (Subgroup.mem_zpowers z)
      · refine hnorm_of_conj w ?_ ?_
        · rw [hcy_left]; exact Subgroup.inv_mem _ (Subgroup.mem_zpowers z)
        · change paperConj z w ∈ Subgroup.zpowers z
          rw [hcy]; exact Subgroup.inv_mem _ (Subgroup.mem_zpowers z)
      · refine hnorm_of_conj w ?_ ?_
        · rw [mul_inv_cancel_right]; exact Subgroup.mem_zpowers w
        · rw [inv_mul_cancel, one_mul]; exact Subgroup.mem_zpowers w
    rw [hgen] at hcl
    exact (Subgroup.mem_normalizer_iff.mp (hcl (Subgroup.mem_top g)) n).mp hn
  refine le_antisymm ?_ (Subgroup.zpowers_le.mpr hz_mem)
  have hcomm_quot : Commute (QuotientGroup.mk x : Γ ⧸ Subgroup.zpowers z)
      (QuotientGroup.mk y : Γ ⧸ Subgroup.zpowers z) := by
    rw [Commute, SemiconjBy, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
    have heq : (x * y)⁻¹ * (y * x) = z := by
      have hyx' : y * x = x * y * z := by rw [← hyx, paperComm_def]; group
      rw [hyx']; group
    rw [heq]
    exact Subgroup.mem_zpowers z
  have hz_mk : (QuotientGroup.mk z : Γ ⧸ Subgroup.zpowers z) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers z)
  have hpi_range : ∀ g : Γ, ∃ i j : ℤ,
      (QuotientGroup.mk g : Γ ⧸ Subgroup.zpowers z) =
        QuotientGroup.mk x ^ i * QuotientGroup.mk y ^ j := by
    have hcl : Subgroup.closure ({x, y, z} : Set Γ) ≤
        Subgroup.comap (QuotientGroup.mk' (Subgroup.zpowers z))
          (Subgroup.closure {QuotientGroup.mk x, QuotientGroup.mk y}) := by
      rw [Subgroup.closure_le]
      rintro w (rfl | rfl | rfl)
      · exact Subgroup.subset_closure (Or.inl rfl)
      · exact Subgroup.subset_closure (Or.inr rfl)
      · change QuotientGroup.mk w ∈ Subgroup.closure {QuotientGroup.mk x, QuotientGroup.mk y}
        rw [hz_mk]; exact Subgroup.one_mem _
    rw [hgen] at hcl
    intro g
    have hg : (QuotientGroup.mk g : Γ ⧸ Subgroup.zpowers z) ∈
        Subgroup.closure ({QuotientGroup.mk x, QuotientGroup.mk y} :
          Set (Γ ⧸ Subgroup.zpowers z)) := hcl (Subgroup.mem_top g)
    generalize (QuotientGroup.mk g : Γ ⧸ Subgroup.zpowers z) = q at hg ⊢
    induction hg using Subgroup.closure_induction with
    | mem u hu =>
      rcases hu with rfl | rfl
      · exact ⟨1, 0, by simp⟩
      · exact ⟨0, 1, by simp⟩
    | one => exact ⟨0, 0, by simp⟩
    | mul u v _ _ ihu ihv =>
      obtain ⟨i₁, j₁, hqu⟩ := ihu
      obtain ⟨i₂, j₂, hqv⟩ := ihv
      refine ⟨i₁ + i₂, j₁ + j₂, ?_⟩
      have hcz : Commute (QuotientGroup.mk y ^ j₁) (QuotientGroup.mk x ^ i₂) :=
        (hcomm_quot.symm.zpow_left j₁).zpow_right i₂
      rw [hqu, hqv, zpow_add, zpow_add]
      calc (QuotientGroup.mk x ^ i₁ * QuotientGroup.mk y ^ j₁) *
            (QuotientGroup.mk x ^ i₂ * QuotientGroup.mk y ^ j₂)
          = QuotientGroup.mk x ^ i₁ * (QuotientGroup.mk y ^ j₁ * QuotientGroup.mk x ^ i₂) *
              QuotientGroup.mk y ^ j₂ := by group
        _ = QuotientGroup.mk x ^ i₁ * (QuotientGroup.mk x ^ i₂ * QuotientGroup.mk y ^ j₁) *
              QuotientGroup.mk y ^ j₂ := by rw [hcz.eq]
        _ = QuotientGroup.mk x ^ i₁ * QuotientGroup.mk x ^ i₂ *
              (QuotientGroup.mk y ^ j₁ * QuotientGroup.mk y ^ j₂) := by group
    | inv u _ ihu =>
      obtain ⟨i, j, hqu⟩ := ihu
      refine ⟨-i, -j, ?_⟩
      have hcz : Commute (QuotientGroup.mk y ^ (-j)) (QuotientGroup.mk x ^ (-i)) :=
        (hcomm_quot.symm.zpow_left (-j)).zpow_right (-i)
      rw [hqu, mul_inv_rev, ← zpow_neg, ← zpow_neg, hcz.eq]
  rw [_root_.commutator_def, Subgroup.commutator_le]
  intro a _ b _
  rw [← QuotientGroup.eq_one_iff]
  obtain ⟨ia, ja, ha⟩ := hpi_range a
  obtain ⟨ib, jb, hb⟩ := hpi_range b
  have hca : Commute (QuotientGroup.mk a : Γ ⧸ Subgroup.zpowers z)
      (QuotientGroup.mk b : Γ ⧸ Subgroup.zpowers z) := by
    rw [ha, hb]
    have h1 : Commute ((QuotientGroup.mk x : Γ ⧸ Subgroup.zpowers z) ^ ia)
        ((QuotientGroup.mk x : Γ ⧸ Subgroup.zpowers z) ^ ib) :=
      ((Commute.refl _).zpow_left ia).zpow_right ib
    have h2 : Commute ((QuotientGroup.mk x : Γ ⧸ Subgroup.zpowers z) ^ ia)
        ((QuotientGroup.mk y : Γ ⧸ Subgroup.zpowers z) ^ jb) :=
      (hcomm_quot.zpow_left ia).zpow_right jb
    have h3 : Commute ((QuotientGroup.mk y : Γ ⧸ Subgroup.zpowers z) ^ ja)
        ((QuotientGroup.mk x : Γ ⧸ Subgroup.zpowers z) ^ ib) :=
      (hcomm_quot.symm.zpow_left ja).zpow_right ib
    have h4 : Commute ((QuotientGroup.mk y : Γ ⧸ Subgroup.zpowers z) ^ ja)
        ((QuotientGroup.mk y : Γ ⧸ Subgroup.zpowers z) ^ jb) :=
      ((Commute.refl _).zpow_left ja).zpow_right jb
    exact (h1.mul_right h2).mul_left (h3.mul_right h4)
  change QuotientGroup.mk (a * b * a⁻¹ * b⁻¹) = 1
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
    QuotientGroup.mk_inv, QuotientGroup.mk_inv]
  calc (QuotientGroup.mk a : Γ ⧸ Subgroup.zpowers z) * QuotientGroup.mk b *
        (QuotientGroup.mk a)⁻¹ * (QuotientGroup.mk b)⁻¹
      = (QuotientGroup.mk a * QuotientGroup.mk b) *
          (QuotientGroup.mk a)⁻¹ * (QuotientGroup.mk b)⁻¹ := rfl
    _ = (QuotientGroup.mk b * QuotientGroup.mk a) *
          (QuotientGroup.mk a)⁻¹ * (QuotientGroup.mk b)⁻¹ := by rw [hca.eq]
    _ = 1 := by group

/-- Derived subgroup $[G, G] = \langle z \rangle$ for all $n, m, \ell \in \mathbb{N}$. -/
theorem commutator_groupG_eq_zpowers (n m ℓ : ℕ) :
    _root_.commutator (GroupG n m ℓ) = Subgroup.zpowers (genZ n m ℓ) :=
  commutator_eq_zpowers_of_three_gens (genX n m ℓ) (genY n m ℓ) (genZ n m ℓ)
    (closure_groupG_eq_top n m ℓ) (paperComm_genY_genX n m ℓ)
    (paperComm_genZ_genX n m ℓ) (paperComm_genZ_genY n m ℓ)

/-- Derived subgroup $[H, H] = \langle c \rangle$ for all $n, m, \ell \in \mathbb{N}$. -/
theorem commutator_groupH_eq_zpowers (n m ℓ : ℕ) :
    _root_.commutator (GroupH n m ℓ) = Subgroup.zpowers (genC n m ℓ) :=
  commutator_eq_zpowers_of_three_gens (genA n m ℓ) (genB n m ℓ) (genC n m ℓ)
    (closure_groupH_eq_top n m ℓ) (paperComm_genB_genA n m ℓ)
    (paperComm_genC_genA n m ℓ) (paperComm_genC_genB n m ℓ)

private lemma frattini_eq_closure_of_three_gens {Γ : Type*} [Group Γ] [Finite Γ]
    (hP : IsPGroup 2 Γ) (x y z : Γ)
    (hgen : Subgroup.closure ({x, y, z} : Set Γ) = ⊤)
    (hcomm : _root_.commutator Γ = Subgroup.zpowers z) :
    frattini Γ = Subgroup.closure ({x ^ 2, y ^ 2, z} : Set Γ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K : Subgroup Γ := Subgroup.closure ({x ^ 2, y ^ 2, z} : Set Γ)
  have hx2K : x ^ 2 ∈ K := Subgroup.subset_closure (Or.inl rfl)
  have hy2K : y ^ 2 ∈ K := Subgroup.subset_closure (Or.inr (Or.inl rfl))
  have hzK : z ∈ K := Subgroup.subset_closure (Or.inr (Or.inr rfl))
  have hcomm_le : _root_.commutator Γ ≤ K := by
    rw [hcomm, Subgroup.zpowers_le]; exact hzK
  have : K.Normal := by
    refine ⟨fun n hn g ↦ ?_⟩
    have hconj : g * n * g⁻¹ = (g * n * g⁻¹ * n⁻¹) * n := by group
    have hc : g * n * g⁻¹ * n⁻¹ ∈ _root_.commutator Γ := by
      rw [_root_.commutator_def]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    rw [hconj]
    exact K.mul_mem (hcomm_le hc) hn
  have hK_frat : K ≤ frattini Γ := by
    rw [hP.frattini_eq_top_agemo_sup_commutator, hcomm, Subgroup.closure_le]
    rintro g (rfl | rfl | rfl)
    · exact Subgroup.mem_sup_left (Subgroup.pow_mem_agemo (Subgroup.mem_top _))
    · exact Subgroup.mem_sup_left (Subgroup.pow_mem_agemo (Subgroup.mem_top _))
    · exact Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
  have hfrat_le : frattini Γ ≤ K := by
    have hcomm_quot : ∀ a b : Γ,
        Commute (QuotientGroup.mk a : Γ ⧸ K) (QuotientGroup.mk b : Γ ⧸ K) := by
      intro a b
      rw [Commute, SemiconjBy, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
      have h1 : (a * b)⁻¹ * (b * a) = b⁻¹ * a⁻¹ * b * a := by group
      have h2 : b⁻¹ * a⁻¹ * b * a ∈ _root_.commutator Γ := by
        rw [_root_.commutator_def]
        have heq : b⁻¹ * a⁻¹ * b * a = b⁻¹ * a⁻¹ * (b⁻¹)⁻¹ * (a⁻¹)⁻¹ := by group
        rw [heq]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
      rw [h1]
      exact hcomm_le h2
    have hquot_comm : IsMulCommutative (Γ ⧸ K) := ⟨⟨fun q₁ q₂ ↦ by
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q₁
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q₂
      exact (hcomm_quot a b).eq⟩⟩
    rw [hP.frattini_le_iff]
    refine ⟨hquot_comm, ?_⟩
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have hg : g ∈ Subgroup.closure ({x, y, z} : Set Γ) := hgen ▸ Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem w hw =>
      rcases hw with rfl | rfl | rfl
      · rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hx2K
      · rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hy2K
      · rw [(QuotientGroup.eq_one_iff _).mpr hzK, one_pow]
    | one => rw [QuotientGroup.mk_one, one_pow]
    | mul a b _ _ iha ihb =>
      rw [QuotientGroup.mk_mul, (hcomm_quot a b).mul_pow, iha, ihb, one_mul]
    | inv a _ iha =>
      rw [QuotientGroup.mk_inv, inv_pow, iha, inv_one]
  exact le_antisymm hfrat_le hK_frat

/-- Frattini subgroup $\Phi(G) = \langle x^2, y^2, z \rangle$ when $1 \le n, m$. -/
theorem frattini_groupG {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    frattini (GroupG n m ℓ) =
      Subgroup.closure {genX n m ℓ ^ 2, genY n m ℓ ^ 2, genZ n m ℓ} :=
  frattini_eq_closure_of_three_gens (isPGroup_two_groupG hn hm) (genX n m ℓ) (genY n m ℓ)
    (genZ n m ℓ) (closure_groupG_eq_top n m ℓ) (commutator_groupG_eq_zpowers n m ℓ)

/-- Frattini subgroup $\Phi(H) = \langle a^2, b^2, c \rangle$ when $1 \le n, m$. -/
theorem frattini_groupH {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    frattini (GroupH n m ℓ) =
      Subgroup.closure {genA n m ℓ ^ 2, genB n m ℓ ^ 2, genC n m ℓ} :=
  frattini_eq_closure_of_three_gens (isPGroup_two_groupH hn hm) (genA n m ℓ) (genB n m ℓ)
    (genC n m ℓ) (closure_groupH_eq_top n m ℓ) (commutator_groupH_eq_zpowers n m ℓ)

private lemma closure_pair_eq_top_of_three_gens {Γ : Type*} [Group Γ] (x y z : Γ)
    (hgen : Subgroup.closure ({x, y, z} : Set Γ) = ⊤) (hyx : paperComm y x = z) :
    Subgroup.closure ({x, y} : Set Γ) = ⊤ := by
  rw [eq_top_iff, ← hgen, Subgroup.closure_le]
  rintro w (rfl | rfl | rfl)
  · exact Subgroup.subset_closure (Or.inl rfl)
  · exact Subgroup.subset_closure (Or.inr rfl)
  · rw [← hyx, paperComm_def]
    have hx : x ∈ Subgroup.closure ({x, y} : Set Γ) := Subgroup.subset_closure (Or.inl rfl)
    have hy : y ∈ Subgroup.closure ({x, y} : Set Γ) := Subgroup.subset_closure (Or.inr rfl)
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
      (Subgroup.inv_mem _ hy) (Subgroup.inv_mem _ hx)) hy) hx

/-- `![genX n m ℓ, genY n m ℓ]` is injective when $1 \le n, m$. -/
theorem injective_pair_groupG {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    Function.Injective ![genX n m ℓ, genY n m ℓ] := by
  let _ := modelGGroup (n := n) (m := m) (ℓ := ℓ) hn hm
  intro i j hij
  have h1 : equivModelG hn hm (![genX n m ℓ, genY n m ℓ] i) =
      equivModelG hn hm (![genX n m ℓ, genY n m ℓ] j) := congrArg _ hij
  fin_cases i <;> fin_cases j <;> try rfl
  · change toModelG hn hm (genX n m ℓ) = toModelG hn hm (genY n m ℓ) at h1
    rw [toModelG_genX, toModelG_genY] at h1
    have hx := congrArg ModelG.xExp h1
    change (1 : ZMod (2 ^ n)) = 0 at hx
    have hlt : 1 < 2 ^ n := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) hn)
    have : NeZero (2 ^ n) := ⟨pow_ne_zero n (by decide)⟩
    have : Fact (1 < 2 ^ n) := ⟨hlt⟩
    have hval := congrArg ZMod.val hx
    rw [ZMod.val_one, ZMod.val_zero] at hval
    exact absurd hval (by decide)
  · change toModelG hn hm (genY n m ℓ) = toModelG hn hm (genX n m ℓ) at h1
    rw [toModelG_genX, toModelG_genY] at h1
    have hx := congrArg ModelG.xExp h1
    change (0 : ZMod (2 ^ n)) = 1 at hx
    have hlt : 1 < 2 ^ n := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) hn)
    have : NeZero (2 ^ n) := ⟨pow_ne_zero n (by decide)⟩
    have : Fact (1 < 2 ^ n) := ⟨hlt⟩
    have hval := congrArg ZMod.val hx
    rw [ZMod.val_one, ZMod.val_zero] at hval
    exact absurd hval (by decide)

/-- `![genA n m ℓ, genB n m ℓ]` is injective when $1 \le n, m$. -/
theorem injective_pair_groupH {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    Function.Injective ![genA n m ℓ, genB n m ℓ] := by
  let _ := modelHGroup (n := n) (m := m) (ℓ := ℓ) hn hm
  intro i j hij
  have h1 : equivModelH hn hm (![genA n m ℓ, genB n m ℓ] i) =
      equivModelH hn hm (![genA n m ℓ, genB n m ℓ] j) := congrArg _ hij
  fin_cases i <;> fin_cases j <;> try rfl
  · change toModelH hn hm (genA n m ℓ) = toModelH hn hm (genB n m ℓ) at h1
    rw [toModelH_genA, toModelH_genB] at h1
    have ha := congrArg ModelH.aExp h1
    change (1 : ZMod (2 ^ n)) = 0 at ha
    have hlt : 1 < 2 ^ n := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) hn)
    have : NeZero (2 ^ n) := ⟨pow_ne_zero n (by decide)⟩
    have : Fact (1 < 2 ^ n) := ⟨hlt⟩
    have hval := congrArg ZMod.val ha
    rw [ZMod.val_one, ZMod.val_zero] at hval
    exact absurd hval (by decide)
  · change toModelH hn hm (genB n m ℓ) = toModelH hn hm (genA n m ℓ) at h1
    rw [toModelH_genA, toModelH_genB] at h1
    have ha := congrArg ModelH.aExp h1
    change (0 : ZMod (2 ^ n)) = 1 at ha
    have hlt : 1 < 2 ^ n := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) hn)
    have : NeZero (2 ^ n) := ⟨pow_ne_zero n (by decide)⟩
    have : Fact (1 < 2 ^ n) := ⟨hlt⟩
    have hval := congrArg ZMod.val ha
    rw [ZMod.val_one, ZMod.val_zero] at hval
    exact absurd hval (by decide)

/-- $\{x, y\}$ is a minimal generating set of `GroupG n m ℓ` when $1 \le n, m$. -/
theorem minimal_generating_pair_groupG {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    Minimal (fun s : Set (GroupG n m ℓ) ↦ Subgroup.closure s = ⊤)
      (Set.range ![genX n m ℓ, genY n m ℓ]) := by
  let _ := modelGGroup (n := n) (m := m) (ℓ := ℓ) hn hm
  have hrange : Set.range ![genX n m ℓ, genY n m ℓ] = {genX n m ℓ, genY n m ℓ} := by
    ext g
    simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
      IsEmpty.exists_iff, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [hrange]
  refine ⟨closure_pair_eq_top_of_three_gens (genX n m ℓ) (genY n m ℓ) (genZ n m ℓ)
    (closure_groupG_eq_top n m ℓ) (paperComm_genY_genX n m ℓ), fun s hs hsub ↦ ?_⟩
  have h1n : (1 : ZMod (2 ^ n)) ≠ 0 := by
    intro h0
    have hlt : 1 < 2 ^ n := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) hn)
    have : NeZero (2 ^ n) := ⟨pow_ne_zero n (by decide)⟩
    have : Fact (1 < 2 ^ n) := ⟨hlt⟩
    have hval := congrArg ZMod.val h0
    rw [ZMod.val_one, ZMod.val_zero] at hval
    exact absurd hval (by decide)
  have h1m : (1 : ZMod (2 ^ m)) ≠ 0 := by
    intro h0
    have hlt : 1 < 2 ^ m := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) hm)
    have : NeZero (2 ^ m) := ⟨pow_ne_zero m (by decide)⟩
    have : Fact (1 < 2 ^ m) := ⟨hlt⟩
    have hval := congrArg ZMod.val h0
    rw [ZMod.val_one, ZMod.val_zero] at hval
    exact absurd hval (by decide)
  have hx_mem : genX n m ℓ ∈ s := by
    by_contra hx
    have hsy : s ⊆ {genY n m ℓ} := fun g hg ↦ by
      rcases hsub hg with rfl | rfl
      · exact absurd hg hx
      · rfl
    have hcl : Subgroup.closure s ≤ Subgroup.zpowers (genY n m ℓ) := by
      rw [Subgroup.closure_le]
      intro g hg
      rw [hsy hg]
      exact Subgroup.mem_zpowers _
    rw [hs] at hcl
    rcases hcl (Subgroup.mem_top (genX n m ℓ)) with ⟨k, hk⟩
    have hM := congrArg (equivModelG hn hm) hk.symm
    change toModelG hn hm (genX n m ℓ) = toModelG hn hm (genY n m ℓ ^ k) at hM
    rw [toModelG_genX, map_zpow, toModelG_genY] at hM
    have hx0 : (⟨0, 1, 0⟩ : ModelG n m ℓ) ^ k = ⟨0, (k : ZMod (2 ^ m)), 0⟩ := by
      let φ : Multiplicative (ZMod (2 ^ m)) →* ModelG n m ℓ :=
        { toFun := fun t ↦ ⟨0, t.toAdd, 0⟩
          map_one' := rfl
          map_mul' := fun a b ↦ by
            rw [mul_modelG_apply hn hm]
            ext <;> simp }
      have h1 : (⟨0, 1, 0⟩ : ModelG n m ℓ) = φ (Multiplicative.ofAdd 1) := rfl
      rw [h1, ← map_zpow]
      simp [φ]
    rw [hx0] at hM
    exact h1n (congrArg ModelG.xExp hM)
  have hy_mem : genY n m ℓ ∈ s := by
    by_contra hy
    have hsx : s ⊆ {genX n m ℓ} := fun g hg ↦ by
      rcases hsub hg with rfl | rfl
      · rfl
      · exact absurd hg hy
    have hcl : Subgroup.closure s ≤ Subgroup.zpowers (genX n m ℓ) := by
      rw [Subgroup.closure_le]
      intro g hg
      rw [hsx hg]
      exact Subgroup.mem_zpowers _
    rw [hs] at hcl
    rcases hcl (Subgroup.mem_top (genY n m ℓ)) with ⟨k, hk⟩
    have hM := congrArg (equivModelG hn hm) hk.symm
    change toModelG hn hm (genY n m ℓ) = toModelG hn hm (genX n m ℓ ^ k) at hM
    rw [toModelG_genY, map_zpow, toModelG_genX] at hM
    have hx0 : (⟨1, 0, 0⟩ : ModelG n m ℓ) ^ k = ⟨(k : ZMod (2 ^ n)), 0, 0⟩ := by
      let φ : Multiplicative (ZMod (2 ^ n)) →* ModelG n m ℓ :=
        { toFun := fun t ↦ ⟨t.toAdd, 0, 0⟩
          map_one' := rfl
          map_mul' := fun a b ↦ by
            rw [mul_modelG_apply hn hm]
            ext <;> simp }
      have h1 : (⟨1, 0, 0⟩ : ModelG n m ℓ) = φ (Multiplicative.ofAdd 1) := rfl
      rw [h1, ← map_zpow]
      simp [φ]
    rw [hx0] at hM
    exact h1m (congrArg ModelG.yExp hM)
  intro g hg
  rcases hg with rfl | rfl
  · exact hx_mem
  · exact hy_mem

/-- $\{a, b\}$ is a minimal generating set of `GroupH n m ℓ` when $1 \le n, m$. -/
theorem minimal_generating_pair_groupH {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    Minimal (fun s : Set (GroupH n m ℓ) ↦ Subgroup.closure s = ⊤)
      (Set.range ![genA n m ℓ, genB n m ℓ]) := by
  let _ := modelHGroup (n := n) (m := m) (ℓ := ℓ) hn hm
  have hrange : Set.range ![genA n m ℓ, genB n m ℓ] = {genA n m ℓ, genB n m ℓ} := by
    ext g
    simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
      IsEmpty.exists_iff, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [hrange]
  refine ⟨closure_pair_eq_top_of_three_gens (genA n m ℓ) (genB n m ℓ) (genC n m ℓ)
    (closure_groupH_eq_top n m ℓ) (paperComm_genB_genA n m ℓ), fun s hs hsub ↦ ?_⟩
  have h1m : (1 : ZMod (2 ^ m)) ≠ 0 := by
    intro h0
    have hlt : 1 < 2 ^ m := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) hm)
    have : NeZero (2 ^ m) := ⟨pow_ne_zero m (by decide)⟩
    have : Fact (1 < 2 ^ m) := ⟨hlt⟩
    have hval := congrArg ZMod.val h0
    rw [ZMod.val_one, ZMod.val_zero] at hval
    exact absurd hval (by decide)
  have ha_mem : genA n m ℓ ∈ s := by
    by_contra ha
    have hsb : s ⊆ {genB n m ℓ} := fun g hg ↦ by
      rcases hsub hg with rfl | rfl
      · exact absurd hg ha
      · rfl
    have hcl : Subgroup.closure s ≤ Subgroup.zpowers (genB n m ℓ) := by
      rw [Subgroup.closure_le]
      intro g hg
      rw [hsb hg]
      exact Subgroup.mem_zpowers _
    rw [hs] at hcl
    rcases hcl (Subgroup.mem_top (genA n m ℓ)) with ⟨k, hk⟩
    let projA : ModelH n m ℓ →* Multiplicative (ZMod 2) :=
      { toFun := fun u ↦ Multiplicative.ofAdd ((u.aExp.val : ZMod 2))
        map_one' := by
          change Multiplicative.ofAdd (((0 : ZMod (2 ^ n)).val : ZMod 2)) = 1
          simp
        map_mul' := fun u v ↦ by
          have hneN : 2 ^ n ≠ 0 := pow_ne_zero n (by decide)
          have : NeZero (2 ^ n) := ⟨hneN⟩
          have h2dvd : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
          change Multiplicative.ofAdd
              ((u.aExp + v.aExp + modelHCarry n m u.bExp v.bExp).val : ZMod 2) =
            Multiplicative.ofAdd (u.aExp.val : ZMod 2) *
              Multiplicative.ofAdd (v.aExp.val : ZMod 2)
          rw [← ofAdd_add]
          congr 1
          have hcarry_even : Even (modelHCarry n m u.bExp v.bExp).val :=
            even_val_modelHCarry hn hm u.bExp v.bExp
          rw [ZMod.val_add, ZMod.val_add]
          have hc0 : ((modelHCarry n m u.bExp v.bExp).val : ZMod 2) = 0 := by
            rcases hcarry_even with ⟨t, ht⟩
            rw [ht, Nat.cast_add, ← two_mul]
            have h2z : (2 : ZMod 2) = 0 := by decide
            rw [h2z, zero_mul]
          rw [← ZMod.natCast_mod _ 2, Nat.mod_mod_of_dvd _ h2dvd, ZMod.natCast_mod]
          push_cast
          rw [← ZMod.natCast_mod _ 2, Nat.mod_mod_of_dvd _ h2dvd, ZMod.natCast_mod]
          push_cast
          rw [hc0, add_zero] }
    have hM := congrArg (projA.comp (toModelH hn hm)) hk.symm
    change projA (toModelH hn hm (genA n m ℓ)) = projA (toModelH hn hm (genB n m ℓ ^ k)) at hM
    rw [map_zpow, toModelH_genA, toModelH_genB, map_zpow] at hM
    have hpb : projA ⟨0, 1, 0⟩ = 1 := by
      change Multiplicative.ofAdd (((0 : ZMod (2 ^ n)).val : ZMod 2)) = 1
      simp
    have hpa : projA ⟨1, 0, 0⟩ = Multiplicative.ofAdd (1 : ZMod 2) := by
      have hlt : 1 < 2 ^ n := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) hn)
      have : NeZero (2 ^ n) := ⟨pow_ne_zero n (by decide)⟩
      have : Fact (1 < 2 ^ n) := ⟨hlt⟩
      change Multiplicative.ofAdd (((1 : ZMod (2 ^ n)).val : ZMod 2)) = _
      rw [ZMod.val_one, Nat.cast_one]
    rw [hpa, hpb, one_zpow] at hM
    exact absurd hM (by decide)
  have hb_mem : genB n m ℓ ∈ s := by
    by_contra hb
    have hsa : s ⊆ {genA n m ℓ} := fun g hg ↦ by
      rcases hsub hg with rfl | rfl
      · rfl
      · exact absurd hg hb
    have hcl : Subgroup.closure s ≤ Subgroup.zpowers (genA n m ℓ) := by
      rw [Subgroup.closure_le]
      intro g hg
      rw [hsa hg]
      exact Subgroup.mem_zpowers _
    rw [hs] at hcl
    rcases hcl (Subgroup.mem_top (genB n m ℓ)) with ⟨k, hk⟩
    have hM := congrArg (equivModelH hn hm) hk.symm
    change toModelH hn hm (genB n m ℓ) = toModelH hn hm (genA n m ℓ ^ k) at hM
    rw [toModelH_genB, map_zpow, toModelH_genA] at hM
    have ha0 : (⟨1, 0, 0⟩ : ModelH n m ℓ) ^ k = ⟨(k : ZMod (2 ^ n)), 0, 0⟩ := by
      let φ : Multiplicative (ZMod (2 ^ n)) →* ModelH n m ℓ :=
        { toFun := fun t ↦ ⟨t.toAdd, 0, 0⟩
          map_one' := rfl
          map_mul' := fun a b ↦ by
            rw [mul_modelH_apply hn hm]
            ext <;> simp }
      have h1 : (⟨1, 0, 0⟩ : ModelH n m ℓ) = φ (Multiplicative.ofAdd 1) := rfl
      rw [h1, ← map_zpow]
      simp [φ]
    rw [ha0] at hM
    exact h1m (congrArg ModelH.bExp hM)
  intro g hg
  rcases hg with rfl | rfl
  · exact ha_mem
  · exact hb_mem

/-- Burnside rank of `GroupG n m ℓ` is $2$ when $1 \le n, m$. -/
theorem rank_groupG {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    Group.rank (GroupG n m ℓ) = 2 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hP := isPGroup_two_groupG (n := n) (m := m) (ℓ := ℓ) hn hm
  let S : Finset (GroupG n m ℓ) := Finset.univ.image ![genX n m ℓ, genY n m ℓ]
  have hS_coe : (S : Set (GroupG n m ℓ)) = Set.range ![genX n m ℓ, genY n m ℓ] := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  have hmin := minimal_generating_pair_groupG (n := n) (m := m) (ℓ := ℓ) hn hm
  have hS_min :
      Minimal (fun T : Finset (GroupG n m ℓ) ↦ Subgroup.closure (T : Set (GroupG n m ℓ)) = ⊤)
        S := by
    refine ⟨?_, fun T hTcl hTS ↦ ?_⟩
    · change Subgroup.closure (S : Set (GroupG n m ℓ)) = ⊤
      rw [hS_coe]; exact hmin.prop
    · have hTS_set : (T : Set (GroupG n m ℓ)) ⊆ Set.range ![genX n m ℓ, genY n m ℓ] :=
        hS_coe ▸ Finset.coe_subset.mpr hTS
      have heq_set : (T : Set (GroupG n m ℓ)) = (S : Set (GroupG n m ℓ)) :=
        (hmin.eq_of_le hTcl hTS_set).trans hS_coe.symm
      exact (Finset.coe_inj.mp heq_set).symm.le
  rw [← hP.card_eq_rank_of_minimal_closure_eq_top hS_min,
    Finset.card_image_of_injective _ (injective_pair_groupG hn hm), Finset.card_fin]

/-- Burnside rank of `GroupH n m ℓ` is $2$ when $1 \le n, m$. -/
theorem rank_groupH {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    Group.rank (GroupH n m ℓ) = 2 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hP := isPGroup_two_groupH (n := n) (m := m) (ℓ := ℓ) hn hm
  let S : Finset (GroupH n m ℓ) := Finset.univ.image ![genA n m ℓ, genB n m ℓ]
  have hS_coe : (S : Set (GroupH n m ℓ)) = Set.range ![genA n m ℓ, genB n m ℓ] := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  have hmin := minimal_generating_pair_groupH (n := n) (m := m) (ℓ := ℓ) hn hm
  have hS_min :
      Minimal (fun T : Finset (GroupH n m ℓ) ↦ Subgroup.closure (T : Set (GroupH n m ℓ)) = ⊤)
        S := by
    refine ⟨?_, fun T hTcl hTS ↦ ?_⟩
    · change Subgroup.closure (S : Set (GroupH n m ℓ)) = ⊤
      rw [hS_coe]; exact hmin.prop
    · have hTS_set : (T : Set (GroupH n m ℓ)) ⊆ Set.range ![genA n m ℓ, genB n m ℓ] :=
        hS_coe ▸ Finset.coe_subset.mpr hTS
      have heq_set : (T : Set (GroupH n m ℓ)) = (S : Set (GroupH n m ℓ)) :=
        (hmin.eq_of_le hTcl hTS_set).trans hS_coe.symm
      exact (Finset.coe_inj.mp heq_set).symm.le
  rw [← hP.card_eq_rank_of_minimal_closure_eq_top hS_min,
    Finset.card_image_of_injective _ (injective_pair_groupH hn hm), Finset.card_fin]

end CardAndStructure

end Papers.arxiv_2508_14169
