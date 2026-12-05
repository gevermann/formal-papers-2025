module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuto Nogata, "Non-isomorphic metacyclic
   $p$-groups of split type with the same group zeta function", arXiv:2512.24546,
   https://arxiv.org/abs/2512.24546v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24546.GeneralSplitLocalEq

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General Split Metacyclic Isomorphism Criterion (Fact 2.3 Counterexample and Repair)

This module formalizes Fact 2.3 (`fac:split-meta-iso`) from Section 2 of Yuto Nogata,
*"Non-isomorphic metacyclic $p$-groups of split type with the same group zeta function"*
(`arXiv:2512.24546`), under standard Lean axioms.

Fact 2.3 in `arXiv:2512.24546v1` states for arbitrary $\alpha, \beta \ge 1$ that
$$G(\alpha, \beta, \gamma_1) \simeq G(\alpha, \beta, \gamma_2) \iff
  \gamma_1, \gamma_2 \in (\mathbb{Z}/\alpha\mathbb{Z})^\times \text{ and }
  \langle \gamma_1 \rangle = \langle \gamma_2 \rangle,$$
omitting the consistency hypothesis $\gamma_1^\beta \equiv \gamma_2^\beta \equiv 1 \pmod{\alpha}$
required for the presentation to represent a semidirect product
$(\mathbb{Z}/\alpha\mathbb{Z}) \rtimes (\mathbb{Z}/\beta\mathbb{Z})$ of order $\alpha\beta$.

## Main declarations

* `Papers.arxiv_2512_24546.fact2_3_counterexample`: genuine counterexample at
  $(\alpha, \beta, \gamma_1, \gamma_2) = (5, 3, 2, 4)$, where $2$ and $4$ are units modulo $5$
  generate distinct subgroups of orders $4$ and $2$, yet $G(5, 3, 2) \simeq G(5, 3, 4)$ (both
  collapse to $\mathbb{Z}/3\mathbb{Z}$).
* `Papers.arxiv_2512_24546.splitMetacyclicGroup_mulEquiv_iff`: full repaired isomorphism
  criterion $M(\alpha, \beta, u_1) \simeq M(\alpha, \beta, u_2) \iff
  \langle u_1 \rangle = \langle u_2 \rangle$ for all $\alpha, \beta \ge 1$ and
  $u_1^\beta = u_2^\beta = 1$.
* `Papers.arxiv_2512_24546.generalSplit_mulEquiv_iff`: repaired Fact 2.3 for
  `GeneralSplitPresentation α β γ₁ ≃* GeneralSplitPresentation α β γ₂` under $\alpha, \beta \ge 1$
  and $\gamma_1^\beta \equiv \gamma_2^\beta \equiv 1 \pmod{\alpha}$.

## Source correspondence

* `main.tex` (`arXiv:2512.24546`):
  * Section 2, Fact 2.3 (`\label{fac:split-meta-iso}`, lines 389–400):
    `fact2_3_counterexample`, `splitMetacyclicGroup_mulEquiv_iff`, `generalSplit_mulEquiv_iff`.

## Formalization Notes

Fact 2.3 (`main.tex:389-400`) requires the additional standing assumption
$\gamma_1^\beta \equiv \gamma_2^\beta \equiv 1 \pmod{\alpha}$; see
`README.md#formalization-notes`.
-/

public section

open scoped commutatorElement

namespace Papers.arxiv_2512_24546

/-! ### 1. Counterexample to Unqualified Fact 2.3 at `(α, β, γ₁, γ₂) = (5, 3, 2, 4)` -/

private lemma generalSplit_conj_pow {α β : ℕ} (γ : ℤ) (k : ℕ) :
    generalSplitGenB α β γ ^ k * generalSplitGenA α β γ *
      (generalSplitGenB α β γ ^ k)⁻¹ =
      generalSplitGenA α β γ ^ (γ ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc generalSplitGenB α β γ ^ (k + 1) * generalSplitGenA α β γ *
          (generalSplitGenB α β γ ^ (k + 1))⁻¹
        = generalSplitGenB α β γ *
            (generalSplitGenB α β γ ^ k * generalSplitGenA α β γ *
              (generalSplitGenB α β γ ^ k)⁻¹) *
            (generalSplitGenB α β γ)⁻¹ := by
          rw [pow_succ', mul_inv_rev]; group
      _ = generalSplitGenB α β γ * (generalSplitGenA α β γ ^ (γ ^ k)) *
            (generalSplitGenB α β γ)⁻¹ := by rw [ih]
      _ = (generalSplitGenB α β γ * generalSplitGenA α β γ *
            (generalSplitGenB α β γ)⁻¹) ^ (γ ^ k) := conj_zpow.symm
      _ = (generalSplitGenA α β γ ^ γ) ^ (γ ^ k) := by rw [conj_generalSplitGenB_genA]
      _ = generalSplitGenA α β γ ^ (γ ^ (k + 1)) := by
          rw [← zpow_mul, mul_comm γ (γ ^ k), pow_succ]

private lemma generalSplit_5_3_2_genA_eq_one : generalSplitGenA 5 3 2 = 1 := by
  have h8 : generalSplitGenA 5 3 2 = generalSplitGenA 5 3 2 ^ (8 : ℤ) := by
    have hc := generalSplit_conj_pow (α := 5) (β := 3) 2 3
    rw [generalSplitGenB_pow, one_mul, inv_one, mul_one] at hc
    simpa using hc
  have h5 : generalSplitGenA 5 3 2 ^ (5 : ℤ) = 1 := by
    exact_mod_cast generalSplitGenA_pow 5 3 2
  have h7 : generalSplitGenA 5 3 2 ^ (7 : ℤ) = 1 := by
    have h1 : generalSplitGenA 5 3 2 ^ (7 : ℤ) * generalSplitGenA 5 3 2 =
        generalSplitGenA 5 3 2 := by
      rw [← zpow_add_one]
      exact h8.symm
    exact mul_right_cancel (b := generalSplitGenA 5 3 2) (by simpa using h1)
  calc generalSplitGenA 5 3 2
      = generalSplitGenA 5 3 2 ^ (1 : ℤ) := (zpow_one _).symm
    _ = generalSplitGenA 5 3 2 ^ ((5 : ℤ) * 3 + (7 : ℤ) * (-2)) := by norm_num
    _ = (generalSplitGenA 5 3 2 ^ (5 : ℤ)) ^ (3 : ℤ) *
          (generalSplitGenA 5 3 2 ^ (7 : ℤ)) ^ (-2 : ℤ) := by
        rw [zpow_add, zpow_mul, zpow_mul]
    _ = 1 := by rw [h5, h7, one_zpow, one_zpow, mul_one]

private lemma generalSplit_5_3_4_genA_eq_one : generalSplitGenA 5 3 4 = 1 := by
  have h64 : generalSplitGenA 5 3 4 = generalSplitGenA 5 3 4 ^ (64 : ℤ) := by
    have hc := generalSplit_conj_pow (α := 5) (β := 3) 4 3
    rw [generalSplitGenB_pow, one_mul, inv_one, mul_one] at hc
    simpa using hc
  have h5 : generalSplitGenA 5 3 4 ^ (5 : ℤ) = 1 := by
    exact_mod_cast generalSplitGenA_pow 5 3 4
  have h63 : generalSplitGenA 5 3 4 ^ (63 : ℤ) = 1 := by
    have h1 : generalSplitGenA 5 3 4 ^ (63 : ℤ) * generalSplitGenA 5 3 4 =
        generalSplitGenA 5 3 4 := by
      rw [← zpow_add_one]
      exact h64.symm
    exact mul_right_cancel (b := generalSplitGenA 5 3 4) (by simpa using h1)
  calc generalSplitGenA 5 3 4
      = generalSplitGenA 5 3 4 ^ (1 : ℤ) := (zpow_one _).symm
    _ = generalSplitGenA 5 3 4 ^ ((5 : ℤ) * (-25) + (63 : ℤ) * 2) := by norm_num
    _ = (generalSplitGenA 5 3 4 ^ (5 : ℤ)) ^ (-25 : ℤ) *
          (generalSplitGenA 5 3 4 ^ (63 : ℤ)) ^ (2 : ℤ) := by
        rw [zpow_add, zpow_mul, zpow_mul]
    _ = 1 := by rw [h5, h63, one_zpow, one_zpow, mul_one]

private noncomputable def generalSplit_5_3_2_mulEquiv_5_3_4 :
    GeneralSplitPresentation 5 3 2 ≃* GeneralSplitPresentation 5 3 4 :=
  let b₄ := generalSplitGenB 5 3 4
  let b₂ := generalSplitGenB 5 3 2
  let f : GeneralSplitPresentation 5 3 2 →* GeneralSplitPresentation 5 3 4 :=
    PresentedGroup.toGroup (f := fun i : Fin 2 ↦ if i = 0 then 1 else b₄) fun r hr ↦ by
      simp only [generalSplitRels_def, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
      rcases hr with rfl | rfl | rfl
      · simp [FreeGroup.lift_apply_of]
      · simp [FreeGroup.lift_apply_of, b₄]
      · simp [FreeGroup.lift_apply_of]
  let g : GeneralSplitPresentation 5 3 4 →* GeneralSplitPresentation 5 3 2 :=
    PresentedGroup.toGroup (f := fun i : Fin 2 ↦ if i = 0 then 1 else b₂) fun r hr ↦ by
      simp only [generalSplitRels_def, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
      rcases hr with rfl | rfl | rfl
      · simp [FreeGroup.lift_apply_of]
      · simp [FreeGroup.lift_apply_of, b₂]
      · simp [FreeGroup.lift_apply_of]
  { toFun := f
    invFun := g
    left_inv := presentedGroup_hom_eq_id (g.comp f) fun i ↦ by
      fin_cases i
      · change g (f (generalSplitGenA 5 3 2)) = generalSplitGenA 5 3 2
        have hfa : f (generalSplitGenA 5 3 2) = 1 := by
          change PresentedGroup.toGroup _ (PresentedGroup.of (0 : Fin 2)) = 1
          simp only [PresentedGroup.toGroup.of, ↓reduceIte]
        rw [hfa, map_one, generalSplit_5_3_2_genA_eq_one]
      · change g (f (generalSplitGenB 5 3 2)) = generalSplitGenB 5 3 2
        have hfb : f (generalSplitGenB 5 3 2) = b₄ := by
          change PresentedGroup.toGroup _ (PresentedGroup.of (1 : Fin 2)) = b₄
          simp [PresentedGroup.toGroup.of]
        have hgb : g b₄ = b₂ := by
          change PresentedGroup.toGroup _ (PresentedGroup.of (1 : Fin 2)) = b₂
          simp [PresentedGroup.toGroup.of]
        rw [hfb, hgb]
    right_inv := presentedGroup_hom_eq_id (f.comp g) fun i ↦ by
      fin_cases i
      · change f (g (generalSplitGenA 5 3 4)) = generalSplitGenA 5 3 4
        have hga : g (generalSplitGenA 5 3 4) = 1 := by
          change PresentedGroup.toGroup _ (PresentedGroup.of (0 : Fin 2)) = 1
          simp only [PresentedGroup.toGroup.of, ↓reduceIte]
        rw [hga, map_one, generalSplit_5_3_4_genA_eq_one]
      · change f (g (generalSplitGenB 5 3 4)) = generalSplitGenB 5 3 4
        have hgb : g (generalSplitGenB 5 3 4) = b₂ := by
          change PresentedGroup.toGroup _ (PresentedGroup.of (1 : Fin 2)) = b₂
          simp [PresentedGroup.toGroup.of]
        have hfb : f b₂ = b₄ := by
          change PresentedGroup.toGroup _ (PresentedGroup.of (1 : Fin 2)) = b₄
          simp [PresentedGroup.toGroup.of]
        rw [hgb, hfb]
    map_mul' := f.map_mul }

/-- **Fact 2.3 Counterexample** (`arXiv:2512.24546`, Section 2, `fac:split-meta-iso`,
`main.tex:389-400`): as stated for arbitrary $\alpha, \beta \ge 1$ without requiring
$\gamma_1^\beta \equiv \gamma_2^\beta \equiv 1 \pmod{\alpha}$, Fact 2.3 is false. At
$(\alpha, \beta, \gamma_1, \gamma_2) = (5, 3, 2, 4)$, both $2$ and $4$ are units modulo $5$
generating distinct subgroups $\langle 2 \rangle \ne \langle 4 \rangle$ in
$(\mathbb{Z}/5\mathbb{Z})^\times$, yet $G(5, 3, 2) \simeq G(5, 3, 4)$ because both presentations
collapse to $\mathbb{Z}/3\mathbb{Z}$. -/
theorem fact2_3_counterexample :
    ∃ (α β : ℕ) (_ : 1 ≤ α) (_ : 1 ≤ β) (γ₁ γ₂ : ℤ) (u₁ u₂ : (ZMod α)ˣ),
      (u₁ : ZMod α) = (γ₁ : ZMod α) ∧
      (u₂ : ZMod α) = (γ₂ : ZMod α) ∧
      Subgroup.zpowers u₁ ≠ Subgroup.zpowers u₂ ∧
      Nonempty (GeneralSplitPresentation α β γ₁ ≃* GeneralSplitPresentation α β γ₂) := by
  let u₁ : (ZMod 5)ˣ := Units.mkOfMulEqOne 2 3 (by decide)
  let u₂ : (ZMod 5)ˣ := Units.mkOfMulEqOne 4 4 (by decide)
  refine ⟨5, 3, by decide, by decide, 2, 4, u₁, u₂, rfl, rfl, ?_,
    ⟨generalSplit_5_3_2_mulEquiv_5_3_4⟩⟩
  intro hzp
  have hu₁_mem : u₁ ∈ Subgroup.zpowers u₂ := by
    rw [← hzp]
    exact Subgroup.mem_zpowers u₁
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hu₁_mem
  have hu₂_sq : u₂ ^ 2 = 1 := by decide
  have hk_cases : u₂ ^ k = 1 ∨ u₂ ^ k = u₂ := by
    have hmod : u₂ ^ k = u₂ ^ (k % 2) := by
      conv_lhs => rw [← Int.emod_add_mul_ediv k 2, zpow_add, zpow_mul, zpow_ofNat, hu₂_sq,
        one_zpow, mul_one]
    have hrem : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases hrem with h0 | h1
    · left; rw [hmod, h0, zpow_zero]
    · right; rw [hmod, h1, zpow_one]
  rcases hk_cases with h1 | h2
  · rw [h1] at hk
    exact (by decide : (1 : (ZMod 5)ˣ) ≠ u₁) hk
  · rw [h2] at hk
    exact (by decide : u₂ ≠ u₁) hk

/-- Unqualified Fact 2.3 (`fac:split-meta-iso`) is false without the consistency hypothesis
$\gamma_1^\beta \equiv \gamma_2^\beta \equiv 1 \pmod{\alpha}$. -/
theorem not_fact2_3_unqualified :
    ¬ ∀ (α β : ℕ), 1 ≤ α → 1 ≤ β → ∀ (γ₁ γ₂ : ℤ) (u₁ u₂ : (ZMod α)ˣ),
      (u₁ : ZMod α) = (γ₁ : ZMod α) → (u₂ : ZMod α) = (γ₂ : ZMod α) →
      (Nonempty (GeneralSplitPresentation α β γ₁ ≃* GeneralSplitPresentation α β γ₂) ↔
        Subgroup.zpowers u₁ = Subgroup.zpowers u₂) := by
  intro hall
  obtain ⟨α, β, hα, hβ, γ₁, γ₂, u₁, u₂, hu₁, hu₂, hne, hiso⟩ := fact2_3_counterexample
  exact hne ((hall α β hα hβ γ₁ γ₂ u₁ u₂ hu₁ hu₂).mp hiso)

/-! ### 2. Local Reduction to Prime-Power Exponents and CRT Synthesis -/

private lemma exists_local_primePow_setup_of_mulEquiv {α β : ℕ} (hα : 1 ≤ α) (hβ : 1 ≤ β)
    {u₁ u₂ : (ZMod α)ˣ} (hu₁ : u₁ ^ β = 1) (hu₂ : u₂ ^ β = 1)
    (Φ : SplitMetacyclicGroup α β u₁ hu₁ ≃* SplitMetacyclicGroup α β u₂ hu₂)
    {p : ℕ} (hp_mem : p ∈ α.primeFactors) :
    let e : ℕ := α.factorization p
    let P : ℕ := p ^ e
    let Q : ℕ := α / P
    let hdvdP : P ∣ α := Nat.ordProj_dvd α p
    let g₀ := (Φ (SplitMetacyclicGroup.a α β u₁ hu₁)) ^ Q
    let x₀ : ZMod α := Multiplicative.toAdd g₀.left
    let y₀ : ZMod β := Multiplicative.toAdd g₀.right
    let x₁ : ZMod α := Multiplicative.toAdd (Φ (SplitMetacyclicGroup.s α β u₁ hu₁)).left
    let y₁ : ZMod β := Multiplicative.toAdd (Φ (SplitMetacyclicGroup.s α β u₁ hu₁)).right
    let π : ZMod α →+* ZMod P := ZMod.castHom hdvdP (ZMod P)
    let u₁' : (ZMod P)ˣ := ZMod.unitsMap hdvdP u₁
    let u₂' : (ZMod P)ˣ := ZMod.unitsMap hdvdP u₂
    let d : ℕ := addOrderOf y₀
    ∃ (qb s₀' : ℕ),
      (∀ q ∈ α.primeFactors, q ≠ p →
        orderOf (ZMod.unitsMap (Nat.ordProj_dvd α q) u₂) ∣ y₀.val) ∧
      d ∣ P ∧ 0 < d ∧
      ((1 + qb * d : ℕ) : ZMod P) = (u₁' : ZMod P) ∧
      (d : ZMod P) ∣ (u₂' : ZMod P) - 1 ∧
      Nat.Coprime (π x₀).val (P / d) ∧
      (∑ j ∈ Finset.range d, ((u₂' ^ (y₀.val : ℤ) : (ZMod P)ˣ) : ZMod P) ^ j).val = d * s₀' ∧
      Nat.gcd ((∑ j ∈ Finset.range d, ((u₂' ^ (y₀.val : ℤ) : (ZMod P)ˣ) : ZMod P) ^ j) *
        (π x₀)).val P = d ∧
      (((u₂' ^ (y₀.val : ℤ) : (ZMod P)ˣ) : ZMod P) - 1) ^ 2 = 0 ∧
      (u₂' ^ (y₀.val : ℤ) : (ZMod P)ˣ) ^ d = 1 ∧
      (∃ qₐ : ℕ, 1 - ((u₂' ^ (y₀.val : ℤ) : (ZMod P)ˣ) : ZMod P) =
        (qₐ : ZMod P) *
          ((∑ j ∈ Finset.range d,
            ((u₂' ^ (y₀.val : ℤ) : (ZMod P)ˣ) : ZMod P) ^ j) * (π x₀))) ∧
      ((u₂' ^ (y₁.val : ℤ) : (ZMod P)ˣ) : ZMod P) * (π x₀) +
        (1 - ((u₂' ^ (y₀.val : ℤ) : (ZMod P)ˣ) : ZMod P)) * (π x₁) =
        (π x₀) + (qb : ZMod P) *
          ((∑ j ∈ Finset.range d,
            ((u₂' ^ (y₀.val : ℤ) : (ZMod P)ˣ) : ZMod P) ^ j) * (π x₀)) := by
  intro e P Q hdvdP g₀ x₀ y₀ x₁ y₁ π u₁' u₂' d
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hp_dvd_α : p ∣ α := Nat.dvd_of_mem_primeFactors hp_mem
  have he_pos : 1 ≤ e := (hp.dvd_iff_one_le_factorization (by omega)).mp hp_dvd_α
  have hPQ : P * Q = α := Nat.mul_div_cancel' hdvdP
  have hdvdQ : Q ∣ α := ⟨P, by rw [mul_comm]; exact hPQ.symm⟩
  have hP_gt1 : 1 < P := Nat.one_lt_pow (by omega) hp.one_lt
  have hP_pos : 0 < P := lt_trans Nat.zero_lt_one hP_gt1
  have hQ_pos : 0 < Q := Nat.div_pos (Nat.le_of_dvd hα hdvdP) hP_pos
  have hcopPQ : Nat.Coprime P Q := by
    have hQ_ord : Q = α / (p ^ e) := rfl
    have heq_mul : (p ^ α.factorization p) * (α / (p ^ α.factorization p)) = α :=
      Nat.mul_div_cancel' (Nat.ordProj_dvd α p)
    have hcop_raw : Nat.Coprime (p ^ α.factorization p) (α / (p ^ α.factorization p)) := by
      have hc := (Nat.coprime_ordCompl hp (by omega : α ≠ 0)).pow_left e
      exact hc
    simpa [P, Q, e] using hcop_raw
  have : NeZero α := ⟨by omega⟩
  have : NeZero β := ⟨by omega⟩
  have : NeZero P := ⟨hP_pos.ne'⟩
  have : NeZero Q := ⟨hQ_pos.ne'⟩
  let a₁ := SplitMetacyclicGroup.a α β u₁ hu₁
  let s₁ := SplitMetacyclicGroup.s α β u₁ hu₁
  let a₂ := SplitMetacyclicGroup.a α β u₂ hu₂
  let g₁ := Φ a₁
  let h₀ := Φ s₁
  have ha₁_ord : orderOf a₁ = α := by
    have h1 : a₁ = SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod α)) := rfl
    rw [h1, orderOf_injective SemidirectProduct.inl SemidirectProduct.inl_injective]
    exact ZMod.addOrderOf_one α
  have hg₁_ord : orderOf g₁ = α :=
    (orderOf_injective Φ.toMonoidHom Φ.injective a₁).trans ha₁_ord
  have hg₀_ord : orderOf g₀ = P := by
    change orderOf (g₁ ^ Q) = P
    rw [orderOf_pow_of_dvd hQ_pos.ne' (hg₁_ord.symm ▸ hdvdQ), hg₁_ord]
    exact Nat.div_eq_of_eq_mul_left hQ_pos hPQ.symm
  have hh₀_conj₁ : h₀ * g₁ * h₀⁻¹ = g₁ ^ (ZMod.cast (u₁ : ZMod α) : ℤ) := by
    have h1 := SplitMetacyclicGroup.conj_s_inl α β u₁ hu₁ 1
    rw [mul_one] at h1
    have h1' : s₁ * a₁ * s₁⁻¹ = a₁ ^ (ZMod.cast (u₁ : ZMod α) : ℤ) := by
      refine h1.trans ?_
      simp only [a₁, SplitMetacyclicGroup.a_def, ← SemidirectProduct.inl.map_zpow, ← ofAdd_zsmul,
        zsmul_eq_mul, mul_one, ZMod.intCast_zmod_cast]
    calc h₀ * g₁ * h₀⁻¹ = Φ (s₁ * a₁ * s₁⁻¹) := by simp [h₀, g₁]
      _ = Φ (a₁ ^ (ZMod.cast (u₁ : ZMod α) : ℤ)) := congrArg Φ h1'
      _ = g₁ ^ (ZMod.cast (u₁ : ZMod α) : ℤ) := map_zpow Φ a₁ _
  have hh₀_conj : h₀ * g₀ * h₀⁻¹ = g₀ ^ (ZMod.cast (u₁ : ZMod α) : ℤ) := by
    calc h₀ * g₀ * h₀⁻¹ = (h₀ * g₁ * h₀⁻¹) ^ Q := conj_pow.symm
      _ = (g₁ ^ (ZMod.cast (u₁ : ZMod α) : ℤ)) ^ Q := by rw [hh₀_conj₁]
      _ = g₀ ^ (ZMod.cast (u₁ : ZMod α) : ℤ) := by
          change (g₁ ^ (ZMod.cast (u₁ : ZMod α) : ℤ)) ^ Q = (g₁ ^ Q) ^ (ZMod.cast (u₁ : ZMod α) : ℤ)
          rw [← zpow_natCast, ← zpow_mul, mul_comm _ (Q : ℤ), zpow_mul, zpow_natCast]
  have ha₂_conj₁ : ∃ rₐ : ℤ, a₂ * g₁ * a₂⁻¹ = g₁ ^ rₐ := by
    have hmem_base : Φ.symm a₂ * a₁ * (Φ.symm a₂)⁻¹ ∈
        SplitMetacyclicGroup.baseSubgroup α β u₁ hu₁ := by
      rw [SplitMetacyclicGroup.mem_baseSubgroup_iff, SemidirectProduct.mul_right,
        SemidirectProduct.mul_right, SemidirectProduct.inv_right]
      simp [a₁]
    rw [SplitMetacyclicGroup.baseSubgroup_eq_range_inl, MonoidHom.mem_range] at hmem_base
    obtain ⟨x, hx⟩ := hmem_base
    obtain ⟨rₐ, hrₐ⟩ := ZMod.intCast_surjective (Multiplicative.toAdd x)
    have hpow : a₁ ^ rₐ = Φ.symm a₂ * a₁ * (Φ.symm a₂)⁻¹ := by
      rw [← hx]
      simp only [a₁, SplitMetacyclicGroup.a_def, ← SemidirectProduct.inl.map_zpow, ← ofAdd_zsmul,
        zsmul_eq_mul, mul_one, hrₐ, ofAdd_toAdd]
    refine ⟨rₐ, ?_⟩
    calc a₂ * g₁ * a₂⁻¹ = Φ (Φ.symm a₂ * a₁ * (Φ.symm a₂)⁻¹) := by simp [g₁]
      _ = Φ (a₁ ^ rₐ) := congrArg Φ hpow.symm
      _ = g₁ ^ rₐ := map_zpow Φ a₁ rₐ
  obtain ⟨rₐ, hrₐ₁⟩ := ha₂_conj₁
  have hrₐ : a₂ * g₀ * a₂⁻¹ = g₀ ^ rₐ := by
    calc a₂ * g₀ * a₂⁻¹ = (a₂ * g₁ * a₂⁻¹) ^ Q := conj_pow.symm
      _ = (g₁ ^ rₐ) ^ Q := by rw [hrₐ₁]
      _ = g₀ ^ rₐ := by
          change (g₁ ^ rₐ) ^ Q = (g₁ ^ Q) ^ rₐ
          rw [← zpow_natCast, ← zpow_mul, mul_comm rₐ (Q : ℤ), zpow_mul, zpow_natCast]
  have hg₀_eq : g₀ = ⟨Multiplicative.ofAdd x₀, Multiplicative.ofAdd y₀⟩ := by
    apply SemidirectProduct.ext <;> simp [x₀, y₀]
  have hh₀_eq : h₀ = ⟨Multiplicative.ofAdd x₁, Multiplicative.ofAdd y₁⟩ := by
    apply SemidirectProduct.ext <;> rfl
  let wUnit : (ZMod α)ˣ := u₂ ^ (ZMod.cast y₀ : ℤ)
  let uhUnit : (ZMod α)ˣ := u₂ ^ (ZMod.cast y₁ : ℤ)
  let w : ZMod α := (wUnit : ZMod α)
  let uh : ZMod α := (uhUnit : ZMod α)
  have hg₀_pow_P : g₀ ^ P = 1 := hg₀_ord ▸ pow_orderOf_eq_one g₀
  have hd_dvd_P : d ∣ P := by
    refine addOrderOf_dvd_of_nsmul_eq_zero ?_
    have hr := congrArg (fun z : SplitMetacyclicGroup α β u₂ hu₂ ↦ Multiplicative.toAdd z.right)
      hg₀_pow_P
    have hpow := splitMetacyclic_pow_nat_gsi hu₂ x₀ y₀ P
    rw [← hg₀_eq] at hpow
    rw [hpow] at hr
    simpa [nsmul_eq_mul] using hr
  have hd_dvd_α : d ∣ α := dvd_trans hd_dvd_P hdvdP
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd_P hP_pos
  let S : ZMod α := ∑ j ∈ Finset.range d, w ^ j
  have hg₀_pow_d : g₀ ^ d = ⟨Multiplicative.ofAdd (S * x₀), 1⟩ := by
    have hpow := splitMetacyclic_pow_nat_gsi hu₂ x₀ y₀ d
    rw [← hg₀_eq] at hpow
    rw [hpow]
    apply SemidirectProduct.ext
    · rfl
    · apply Multiplicative.toAdd.injective
      simp only [toAdd_ofAdd, toAdd_one, ← nsmul_eq_mul]
      exact addOrderOf_nsmul_eq_zero y₀
  have hSx₀_gcd : Nat.gcd (S * x₀).val α = Q * d := by
    have hord_gd : orderOf (g₀ ^ d) = P / d := by
      rw [orderOf_pow_of_dvd hd_pos.ne' (hg₀_ord.symm ▸ hd_dvd_P), hg₀_ord]
    have hord_inl : orderOf (g₀ ^ d) = addOrderOf (S * x₀) := by
      have hinl : g₀ ^ d = SemidirectProduct.inl (Multiplicative.ofAdd (S * x₀)) := hg₀_pow_d
      rw [hinl, orderOf_injective SemidirectProduct.inl SemidirectProduct.inl_injective]
      rfl
    have hadd_ord : addOrderOf (S * x₀) = α / α.gcd (S * x₀).val := by
      conv_lhs => rw [← ZMod.natCast_zmod_val (S * x₀)]
      exact ZMod.addOrderOf_coe (S * x₀).val (NeZero.ne α)
    rw [hord_gd, hadd_ord] at hord_inl
    have hdiv_pos : 0 < P / d := Nat.div_pos (Nat.le_of_dvd hP_pos hd_dvd_P) hd_pos
    have hmul_eq : α.gcd (S * x₀).val * (P / d) = (Q * d) * (P / d) := by
      calc α.gcd (S * x₀).val * (P / d)
          = α.gcd (S * x₀).val * (α / α.gcd (S * x₀).val) := by rw [hord_inl]
        _ = α := Nat.mul_div_cancel' (Nat.gcd_dvd_left α _)
        _ = Q * P := by rw [mul_comm Q P]; exact hPQ.symm
        _ = Q * (d * (P / d)) := by rw [Nat.mul_div_cancel' hd_dvd_P]
        _ = (Q * d) * (P / d) := by ring
    rw [Nat.gcd_comm]
    exact Nat.eq_of_mul_eq_mul_right hdiv_pos hmul_eq
  let nₐ : ℕ := rₐ.natMod P + P
  have hnₐ_pow : g₀ ^ rₐ = g₀ ^ nₐ := zpow_eq_pow_natMod_add_gsi hg₀_pow_P rₐ
  let nb : ℕ := (ZMod.cast (u₁ : ZMod α) : ℤ).natMod P + P
  have hnb_pow : g₀ ^ (ZMod.cast (u₁ : ZMod α) : ℤ) = g₀ ^ nb :=
    zpow_eq_pow_natMod_add_gsi hg₀_pow_P (ZMod.cast (u₁ : ZMod α) : ℤ)
  have hnb_castP : (nb : ZMod P) = (u₁' : ZMod P) := by
    dsimp only [nb]
    rw [Nat.cast_add, ZMod.natCast_self, add_zero]
    let hs : ℤ := (ZMod.cast (u₁ : ZMod α) : ℤ)
    have hnn : 0 ≤ hs % (P : ℤ) := Int.emod_nonneg hs (Int.natCast_ne_zero.mpr (NeZero.ne P))
    have hmod : ((hs.natMod P : ℕ) : ZMod P) = (hs : ZMod P) := by
      have hcast : ((hs.natMod P : ℕ) : ℤ) = hs % (P : ℤ) := Int.toNat_of_nonneg hnn
      rw [← Int.cast_natCast, hcast, ZMod.intCast_mod]
    rw [hmod]
    change (hs : ZMod P) = ((ZMod.unitsMap hdvdP u₁ : (ZMod P)ˣ) : ZMod P)
    rw [ZMod.unitsMap_val]
    change (hs : ZMod P) = ZMod.castHom hdvdP (ZMod P) (u₁ : ZMod α)
    conv_rhs => rw [← ZMod.intCast_zmod_cast (u₁ : ZMod α), map_intCast]
  have hd_nₐ : d ∣ nₐ - 1 := by
    refine addOrderOf_dvd_of_nsmul_eq_zero ?_
    have hr := congrArg (fun z : SplitMetacyclicGroup α β u₂ hu₂ ↦ Multiplicative.toAdd z.right)
      (hrₐ.trans hnₐ_pow)
    have hpow := splitMetacyclic_pow_nat_gsi hu₂ x₀ y₀ nₐ
    rw [← hg₀_eq] at hpow
    rw [hpow] at hr
    simp only [a₂, SplitMetacyclicGroup.a_def, hg₀_eq, SemidirectProduct.mul_right,
      SemidirectProduct.right_inl, SemidirectProduct.inv_right, one_mul, inv_one, mul_one,
      toAdd_ofAdd] at hr
    have hsub : ((nₐ - 1 : ℕ) : ZMod β) * y₀ = 0 := by
      rw [Nat.cast_sub (by omega : 1 ≤ nₐ), Nat.cast_one]
      linear_combination hr.symm
    simpa [nsmul_eq_mul] using hsub
  have hd_nb : d ∣ nb - 1 := by
    refine addOrderOf_dvd_of_nsmul_eq_zero ?_
    have hr := congrArg (fun z : SplitMetacyclicGroup α β u₂ hu₂ ↦ Multiplicative.toAdd z.right)
      (hh₀_conj.trans hnb_pow)
    have hpow := splitMetacyclic_pow_nat_gsi hu₂ x₀ y₀ nb
    rw [← hg₀_eq] at hpow
    rw [hpow] at hr
    simp only [hh₀_eq, hg₀_eq, SemidirectProduct.mul_right, SemidirectProduct.inv_right,
      toAdd_mul, toAdd_inv, toAdd_ofAdd] at hr
    have hsub : ((nb - 1 : ℕ) : ZMod β) * y₀ = 0 := by
      rw [Nat.cast_sub (by omega : 1 ≤ nb), Nat.cast_one]
      linear_combination hr.symm
    simpa [nsmul_eq_mul] using hsub
  let qₐ : ℕ := (nₐ - 1) / d
  let qb : ℕ := (nb - 1) / d
  have hnₐ_eq : nₐ = 1 + qₐ * d := by
    have h1 : qₐ * d = nₐ - 1 := Nat.div_mul_cancel hd_nₐ
    have h2 : 1 ≤ nₐ := by dsimp only [nₐ]; omega
    omega
  have hnb_eq : nb = 1 + qb * d := by
    have h1 : qb * d = nb - 1 := Nat.div_mul_cancel hd_nb
    have h2 : 1 ≤ nb := by dsimp only [nb]; omega
    omega
  have h1_sub_w : 1 - w = (qₐ : ZMod α) * (S * x₀) := by
    have hl := congrArg (fun z : SplitMetacyclicGroup α β u₂ hu₂ ↦ Multiplicative.toAdd z.left)
      (hrₐ.trans hnₐ_pow)
    rw [hnₐ_eq, add_comm 1, pow_add, pow_one, mul_comm qₐ d, pow_mul, hg₀_pow_d, hg₀_eq] at hl
    have hgd_q : (⟨Multiplicative.ofAdd (S * x₀), 1⟩ : SplitMetacyclicGroup α β u₂ hu₂) ^ qₐ =
        ⟨Multiplicative.ofAdd ((qₐ : ZMod α) * (S * x₀)), 1⟩ := by
      simpa [nsmul_eq_mul] using splitMetacyclic_pow_nat_gsi hu₂ (S * x₀) 0 qₐ
    rw [hgd_q] at hl
    simp only [a₂, SplitMetacyclicGroup.a_def, SemidirectProduct.mul_left,
      SemidirectProduct.mul_right, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
      SemidirectProduct.inv_left, map_one, inv_one, MulAut.one_apply, map_inv, toAdd_mul,
      toAdd_inv, toAdd_ofAdd, toAdd_one, zero_add,
      SplitMetacyclicGroup.action_apply_toAdd] at hl
    have hw1 : ((u₂ ^ (ZMod.cast y₀ : ℤ) : (ZMod α)ˣ) : ZMod α) * 1 = w := mul_one w
    rw [hw1] at hl
    linear_combination hl
  have huh_x₀ : uh * x₀ + (1 - w) * x₁ = x₀ + (qb : ZMod α) * (S * x₀) := by
    have hl := congrArg (fun z : SplitMetacyclicGroup α β u₂ hu₂ ↦ Multiplicative.toAdd z.left)
      (hh₀_conj.trans hnb_pow)
    rw [hnb_eq, add_comm 1, pow_add, pow_one, mul_comm qb d, pow_mul, hg₀_pow_d, hg₀_eq, hh₀_eq]
      at hl
    have hgd_q : (⟨Multiplicative.ofAdd (S * x₀), 1⟩ : SplitMetacyclicGroup α β u₂ hu₂) ^ qb =
        ⟨Multiplicative.ofAdd ((qb : ZMod α) * (S * x₀)), 1⟩ := by
      simpa [nsmul_eq_mul] using splitMetacyclic_pow_nat_gsi hu₂ (S * x₀) 0 qb
    rw [hgd_q] at hl
    simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, SemidirectProduct.inv_left,
      map_one, MulAut.one_apply, toAdd_mul, toAdd_inv, toAdd_ofAdd,
      SplitMetacyclicGroup.action_apply_toAdd] at hl
    have hneg_act : ((u₂ ^ (ZMod.cast (y₁ + y₀) : ℤ) : (ZMod α)ˣ) : ZMod α) *
        ((u₂ ^ (ZMod.cast (-y₁) : ℤ) : (ZMod α)ˣ) : ZMod α) = w := by
      rw [← Units.val_mul, ← zpow_add]
      congr 1
      have hdvd : (β : ℤ) ∣
          ((ZMod.cast (y₁ + y₀) : ℤ) + (ZMod.cast (-y₁) : ℤ)) - (ZMod.cast y₀ : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast; ring
      obtain ⟨q, hq⟩ := hdvd
      have heq : (ZMod.cast (y₁ + y₀) : ℤ) + (ZMod.cast (-y₁) : ℤ) =
          (ZMod.cast y₀ : ℤ) + (β : ℤ) * q := by linarith
      rw [heq, zpow_add, zpow_mul, zpow_natCast, hu₂, one_zpow, mul_one]
    rw [← mul_assoc, hneg_act] at hl
    linear_combination hl
  have hwS_zero : (w - 1) * S = 0 := by
    dsimp only [S]
    rw [mul_comm, geom_sum_mul]
    have hwd : w ^ d = 1 := by
      dsimp only [w, wUnit]
      rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, ← Units.val_one]
      congr 1
      have hdvd : (β : ℤ) ∣ (ZMod.cast y₀ : ℤ) * (d : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast; rw [mul_comm, ← nsmul_eq_mul]; exact addOrderOf_nsmul_eq_zero y₀
      obtain ⟨q, hq⟩ := hdvd
      rw [hq, zpow_mul, zpow_natCast, hu₂, one_zpow]
    rw [hwd, sub_self]
  have hw_sq : (w - 1) ^ 2 = 0 := by
    calc (w - 1) ^ 2 = (w - 1) * (-(1 - w)) := by ring
      _ = (w - 1) * (-((qₐ : ZMod α) * (S * x₀))) := by rw [h1_sub_w]
      _ = -((qₐ : ZMod α) * x₀) * ((w - 1) * S) := by ring
      _ = 0 := by rw [hwS_zero, mul_zero]
  have hd_S : d ∣ S.val := by
    have hd_Sx₀ : d ∣ (S * x₀).val :=
      dvd_trans (dvd_mul_left d Q) (hSx₀_gcd ▸ Nat.gcd_dvd_left _ α)
    obtain ⟨mSx, hmSx⟩ := hd_Sx₀
    have hSx₀_cast : S * x₀ = (d : ZMod α) * (mSx : ZMod α) := by
      rw [← ZMod.natCast_zmod_val (S * x₀), hmSx, Nat.cast_mul]
    have h1w_cast : 1 - w = (d : ZMod α) * ((qₐ : ZMod α) * (mSx : ZMod α)) := by
      rw [h1_sub_w, hSx₀_cast]; ring
    have hw_pow_d : ∀ j : ℕ, ∃ r : ZMod α, w ^ j = 1 + (d : ZMod α) * r := by
      intro j
      induction j with
      | zero => exact ⟨0, by simp⟩
      | succ j ih =>
        obtain ⟨r, hr⟩ := ih
        have hw1 : w = 1 - (1 - w) := by ring
        refine ⟨r - (qₐ : ZMod α) * (mSx : ZMod α) * (1 + (d : ZMod α) * r), ?_⟩
        rw [pow_succ, hr]
        conv_lhs => rhs; rw [hw1, h1w_cast]
        ring
    choose r hr using hw_pow_d
    have hS_cast : S = (d : ZMod α) * (1 + ∑ j ∈ Finset.range d, r j) := by
      dsimp only [S]
      simp_rw [hr]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        ← Finset.mul_sum]
      ring
    let cS : ℕ := (1 + ∑ j ∈ Finset.range d, r j).val
    have hval : (d * cS) % α = S.val := by
      rw [← ZMod.val_natCast, Nat.cast_mul, ZMod.natCast_zmod_val, ← hS_cast]
    rw [← hval]
    exact (Nat.dvd_mod_iff hd_dvd_α).mpr (dvd_mul_right d cS)
  have hQ_dvd_Sx₀ : Q ∣ (S * x₀).val :=
    dvd_trans (dvd_mul_right Q d) (hSx₀_gcd ▸ Nat.gcd_dvd_left _ α)
  have hw_mod_Q : ZMod.castHom hdvdQ (ZMod Q) w = 1 := by
    have hSx₀_Q : ZMod.castHom hdvdQ (ZMod Q) (S * x₀) = 0 := by
      obtain ⟨k, hk⟩ := hQ_dvd_Sx₀
      rw [← ZMod.natCast_zmod_val (S * x₀), hk, Nat.cast_mul, map_mul, map_natCast,
        ZMod.natCast_self, zero_mul]
    have h1w := congrArg (ZMod.castHom hdvdQ (ZMod Q)) h1_sub_w
    rw [map_sub, map_one, map_mul, hSx₀_Q, mul_zero, sub_eq_zero] at h1w
    exact h1w.symm
  have h_ord_q_dvd_y₀ : ∀ q ∈ α.primeFactors, q ≠ p →
      orderOf (ZMod.unitsMap (Nat.ordProj_dvd α q) u₂) ∣ y₀.val := by
    intro q hq hqp
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_dvd_α : q ^ α.factorization q ∣ α := Nat.ordProj_dvd α q
    have hq_dvd_Q : q ^ α.factorization q ∣ Q := by
      have hcop_qP : Nat.Coprime (q ^ α.factorization q) P :=
        ((hq_prime.coprime_iff_not_dvd.mpr fun hqp' ↦
          hqp ((Nat.prime_dvd_prime_iff_eq hq_prime hp).mp hqp')).pow_left _).pow_right e
      have hdvd_PQ : q ^ α.factorization q ∣ P * Q := hPQ ▸ hq_dvd_α
      exact hcop_qP.dvd_of_dvd_mul_left hdvd_PQ
    have hw_q : ((ZMod.unitsMap hq_dvd_α wUnit : (ZMod (q ^ α.factorization q))ˣ) :
        ZMod (q ^ α.factorization q)) = 1 := by
      rw [ZMod.unitsMap_val]
      have hcomp := ZMod.castHom_comp (m := Q) (d := α) (n := q ^ α.factorization q) hq_dvd_Q hdvdQ
      have hw' : ZMod.castHom hq_dvd_α (ZMod (q ^ α.factorization q)) w = 1 := by
        rw [← hcomp]
        change ZMod.castHom hq_dvd_Q (ZMod (q ^ α.factorization q))
          (ZMod.castHom hdvdQ (ZMod Q) w) = 1
        rw [hw_mod_Q, map_one]
      exact hw'
    have huq_pow : (ZMod.unitsMap hq_dvd_α u₂) ^ (ZMod.cast y₀ : ℤ) = 1 := by
      have h1 : ZMod.unitsMap hq_dvd_α wUnit = 1 := Units.ext hw_q
      simpa [wUnit] using h1
    rw [ZMod.cast_eq_val, zpow_natCast] at huq_pow
    exact orderOf_dvd_of_pow_eq_one huq_pow
  let x₀' : ZMod P := π x₀
  let x₁' : ZMod P := π x₁
  let wUnit' : (ZMod P)ˣ := ZMod.unitsMap hdvdP wUnit
  let uhUnit' : (ZMod P)ˣ := ZMod.unitsMap hdvdP uhUnit
  let w' : ZMod P := (wUnit' : ZMod P)
  let uh' : ZMod P := (uhUnit' : ZMod P)
  let S' : ZMod P := ∑ j ∈ Finset.range d, w' ^ j
  have hw'_eq : w' = π w := ZMod.unitsMap_val hdvdP wUnit
  have huh'_eq : uh' = π uh := ZMod.unitsMap_val hdvdP uhUnit
  have hS'_eq : S' = π S := by
    dsimp only [S', S]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_pow, hw'_eq]
  have hwUnit'_pow : wUnit' = u₂' ^ (y₀.val : ℤ) := by
    dsimp only [wUnit', u₂', wUnit]
    rw [map_zpow, ZMod.cast_eq_val]
  have huhUnit'_pow : uhUnit' = u₂' ^ (y₁.val : ℤ) := by
    dsimp only [uhUnit', u₂', uhUnit]
    rw [map_zpow, ZMod.cast_eq_val]
  have hw'_sq : (w' - 1) ^ 2 = 0 := by
    have h1 := congrArg π hw_sq
    rw [map_pow, map_sub, map_one, map_zero, ← hw'_eq] at h1
    exact h1
  have h1_sub_w' : 1 - w' = (qₐ : ZMod P) * (S' * x₀') := by
    have h1 := congrArg π h1_sub_w
    simpa [hw'_eq, hS'_eq, x₀'] using h1
  have huh_x₀' : uh' * x₀' + (1 - w') * x₁' = x₀' + (qb : ZMod P) * (S' * x₀') := by
    have h1 := congrArg π huh_x₀
    simpa [huh'_eq, hw'_eq, hS'_eq, x₀', x₁'] using h1
  have hSx₀'_gcd : Nat.gcd (S' * x₀').val P = d := by
    have hrem : (S' * x₀').val = (S * x₀).val % P := by
      have hcast : S' * x₀' = π (S * x₀) := by rw [hS'_eq, map_mul]
      have hval_eq : (π (S * x₀)).val = (S * x₀).val % P := by
        conv_lhs => rw [← ZMod.natCast_zmod_val (S * x₀), map_natCast, ZMod.val_natCast]
      rw [hcast, hval_eq]
    rw [hrem, ← Nat.gcd_rec P (S * x₀).val, Nat.gcd_comm]
    obtain ⟨k, hk⟩ := hQ_dvd_Sx₀
    have h1 : Nat.gcd (Q * k) (Q * P) = Q * d := by
      rw [← hk, mul_comm Q P, hPQ]; exact hSx₀_gcd
    rw [Nat.gcd_mul_left] at h1
    have h2 : Nat.gcd k P = d := Nat.eq_of_mul_eq_mul_left hQ_pos h1
    rw [hk, gcd_mul_left_cancel_of_coprime hcopPQ k]
    exact h2
  obtain ⟨s₀, hs₀_α⟩ := hd_S
  have hd_S' : d ∣ S'.val := by
    have hrem : S'.val = S.val % P := by
      have hval_eq : (π S).val = S.val % P := by
        conv_lhs => rw [← ZMod.natCast_zmod_val S, map_natCast, ZMod.val_natCast]
      rw [hS'_eq, hval_eq]
    rw [hrem]
    exact (Nat.dvd_mod_iff hd_dvd_P).mpr ⟨s₀, hs₀_α⟩
  obtain ⟨s₀', hs₀'⟩ := hd_S'
  have hcop_x₀' : Nat.Coprime x₀'.val (P / d) := by
    have hgcd_prod : Nat.gcd (S'.val * x₀'.val) P = d := by
      rw [Nat.gcd_comm, Nat.gcd_rec, ← ZMod.val_mul]
      exact hSx₀'_gcd
    have hP_eq : P = d * (P / d) := (Nat.mul_div_cancel' hd_dvd_P).symm
    rw [hs₀', mul_assoc] at hgcd_prod
    conv_lhs at hgcd_prod => rhs; rw [hP_eq]
    rw [Nat.gcd_mul_left] at hgcd_prod
    have hcop_mul : Nat.Coprime (s₀' * x₀'.val) (P / d) :=
      Nat.eq_of_mul_eq_mul_left hd_pos (hgcd_prod.trans (mul_one d).symm)
    exact Nat.Coprime.of_dvd_left (dvd_mul_left x₀'.val s₀') hcop_mul
  have hd_u₂' : (d : ZMod P) ∣ (u₂' : ZMod P) - 1 := by
    have hcomm_le : commutator (SplitMetacyclicGroup α β u₂ hu₂) ≤ Subgroup.zpowers g₁ := by
      change ⁅(⊤ : Subgroup (SplitMetacyclicGroup α β u₂ hu₂)), ⊤⁆ ≤ Subgroup.zpowers g₁
      rw [Subgroup.commutator_le]
      intro x _ y _
      have hcomm1 : ⁅Φ.symm x, Φ.symm y⁆ ∈ Subgroup.zpowers a₁ := by
        have hright : (⁅Φ.symm x, Φ.symm y⁆).right = 1 := by
          simp only [commutatorElement_def, SemidirectProduct.mul_right,
            SemidirectProduct.inv_right]
          rw [mul_comm (Φ.symm x).right, mul_inv_cancel_right, mul_inv_cancel]
        obtain ⟨k, hk⟩ :=
          ZMod.intCast_surjective (Multiplicative.toAdd (⁅Φ.symm x, Φ.symm y⁆).left)
        refine ⟨k, SemidirectProduct.ext ?_ ?_⟩
        · simp only [a₁, SplitMetacyclicGroup.a_def, ← SemidirectProduct.inl.map_zpow,
            ← ofAdd_zsmul, zsmul_eq_mul, mul_one, hk, SemidirectProduct.left_inl]
          rw [ofAdd_toAdd]
        · simp only [a₁, SplitMetacyclicGroup.a_def, ← SemidirectProduct.inl.map_zpow,
            SemidirectProduct.right_inl, hright]
      obtain ⟨k, hk⟩ := hcomm1
      refine ⟨k, ?_⟩
      calc g₁ ^ k = Φ (a₁ ^ k) := (map_zpow Φ a₁ k).symm
        _ = Φ ⁅Φ.symm x, Φ.symm y⁆ := congrArg Φ hk
        _ = ⁅Φ (Φ.symm x), Φ (Φ.symm y)⁆ := map_commutatorElement Φ (Φ.symm x) (Φ.symm y)
        _ = ⁅x, y⁆ := by simp
    have hu₂_mem : SemidirectProduct.inl (φ := SplitMetacyclicGroup.action α β u₂ hu₂)
        (Multiplicative.ofAdd ((u₂ : ZMod α) - 1)) ∈ Subgroup.zpowers g₁ := by
      apply hcomm_le
      rw [SplitMetacyclicGroup.commutator_eq_zpowers]
      exact Subgroup.mem_zpowers _
    obtain ⟨mz, hmz⟩ := hu₂_mem
    have hpowQ : g₀ ^ mz = SemidirectProduct.inl (φ := SplitMetacyclicGroup.action α β u₂ hu₂)
        (Multiplicative.ofAdd ((Q : ZMod α) * ((u₂ : ZMod α) - 1))) := by
      have h1 := congrArg (· ^ Q) hmz
      rw [← zpow_natCast, ← zpow_mul, mul_comm mz (Q : ℤ), zpow_mul, zpow_natCast] at h1
      change g₀ ^ mz = _ at h1
      rw [h1, ← SemidirectProduct.inl.map_pow, ← ofAdd_nsmul, nsmul_eq_mul]
    let m' : ℕ := mz.natMod P + P
    have hm' : g₀ ^ m' = SemidirectProduct.inl (φ := SplitMetacyclicGroup.action α β u₂ hu₂)
        (Multiplicative.ofAdd ((Q : ZMod α) * ((u₂ : ZMod α) - 1))) :=
      (zpow_eq_pow_natMod_add_gsi hg₀_pow_P mz).symm.trans hpowQ
    have hd_m' : d ∣ m' := by
      refine addOrderOf_dvd_of_nsmul_eq_zero ?_
      have hr := congrArg (fun z : SplitMetacyclicGroup α β u₂ hu₂ ↦ Multiplicative.toAdd z.right)
        hm'
      have hpow := splitMetacyclic_pow_nat_gsi hu₂ x₀ y₀ m'
      rw [← hg₀_eq] at hpow
      rw [hpow] at hr
      simp only [SemidirectProduct.right_inl, toAdd_one, toAdd_ofAdd] at hr
      simpa [nsmul_eq_mul] using hr
    obtain ⟨qm, hqm⟩ := hd_m'
    rw [hqm, pow_mul, hg₀_pow_d] at hm'
    have hgd_qm : (⟨Multiplicative.ofAdd (S * x₀), 1⟩ : SplitMetacyclicGroup α β u₂ hu₂) ^ qm =
        ⟨Multiplicative.ofAdd ((qm : ZMod α) * (S * x₀)), 1⟩ := by
      simpa [nsmul_eq_mul] using splitMetacyclic_pow_nat_gsi hu₂ (S * x₀) 0 qm
    rw [hgd_qm] at hm'
    have hl := congrArg (fun z : SplitMetacyclicGroup α β u₂ hu₂ ↦ Multiplicative.toAdd z.left) hm'
    simp only [SemidirectProduct.left_inl, toAdd_ofAdd] at hl
    have hl' := congrArg π hl
    have hd_Qmul : (d : ZMod P) ∣ (Q : ZMod P) * ((u₂' : ZMod P) - 1) := by
      have hS'_div : (d : ZMod P) ∣ S' := ⟨(s₀' : ZMod P), by
        rw [← ZMod.natCast_zmod_val S', hs₀', Nat.cast_mul]⟩
      have heq : (Q : ZMod P) * ((u₂' : ZMod P) - 1) = (qm : ZMod P) * (S' * x₀') := by
        rw [map_mul, map_natCast, map_mul, ← hS'_eq] at hl'
        rw [map_mul, map_sub, map_one, map_natCast] at hl'
        have hu₂_pi : π (u₂ : ZMod α) = (u₂' : ZMod P) := by
          change ZMod.castHom hdvdP (ZMod P) (u₂ : ZMod α) =
            ((ZMod.unitsMap hdvdP u₂ : (ZMod P)ˣ) : ZMod P)
          rw [ZMod.unitsMap_val]
          rfl
        change (qm : ZMod P) * (S' * x₀') = (Q : ZMod P) * (π (u₂ : ZMod α) - 1) at hl'
        rw [hu₂_pi] at hl'
        exact hl'.symm
      rw [heq]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hS'_div x₀') _
    have hbezQ : ((Nat.gcdA Q P : ℤ) : ZMod P) * (Q : ZMod P) = 1 := by
      have h := Nat.gcd_eq_gcd_ab Q P
      rw [hcopPQ.symm.gcd_eq_one, Nat.cast_one] at h
      have hcast := congrArg (fun z : ℤ ↦ (z : ZMod P)) h
      push_cast at hcast
      rw [ZMod.natCast_self, zero_mul, add_zero] at hcast
      linear_combination -hcast
    obtain ⟨cd, hcd⟩ := hd_Qmul
    refine ⟨((Nat.gcdA Q P : ℤ) : ZMod P) * cd, ?_⟩
    calc (u₂' : ZMod P) - 1
        = (((Nat.gcdA Q P : ℤ) : ZMod P) * (Q : ZMod P)) * ((u₂' : ZMod P) - 1) := by
            rw [hbezQ, one_mul]
      _ = ((Nat.gcdA Q P : ℤ) : ZMod P) * ((Q : ZMod P) * ((u₂' : ZMod P) - 1)) := by ring
      _ = ((Nat.gcdA Q P : ℤ) : ZMod P) * ((d : ZMod P) * cd) := by rw [hcd]
      _ = (d : ZMod P) * (((Nat.gcdA Q P : ℤ) : ZMod P) * cd) := by ring
  have hw_pow_d : wUnit' ^ d = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    change w' ^ d = 1
    have h1 : w ^ d = 1 := by
      dsimp only [w, wUnit]
      rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, ← Units.val_one]
      congr 1
      have hdvd : (β : ℤ) ∣ (ZMod.cast y₀ : ℤ) * (d : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast; rw [mul_comm, ← nsmul_eq_mul]; exact addOrderOf_nsmul_eq_zero y₀
      obtain ⟨q, hq⟩ := hdvd
      rw [hq, zpow_mul, zpow_natCast, hu₂, one_zpow]
    have h2 := congrArg π h1
    simpa [hw'_eq] using h2
  have hu₁_cast : ((1 + qb * d : ℕ) : ZMod P) = (u₁' : ZMod P) := by
    rw [← hnb_eq]; exact hnb_castP
  refine ⟨qb, s₀', h_ord_q_dvd_y₀, hd_dvd_P, hd_pos, hu₁_cast, hd_u₂', hcop_x₀', ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [← hwUnit'_pow]
    exact hs₀'
  · rw [← hwUnit'_pow]
    exact hSx₀'_gcd
  · simpa [hwUnit'_pow, w'] using hw'_sq
  · simpa [hwUnit'_pow] using hw_pow_d
  · refine ⟨qₐ, ?_⟩
    rw [← hwUnit'_pow]
    exact h1_sub_w'
  · rw [← huhUnit'_pow, ← hwUnit'_pow]
    exact huh_x₀'

private lemma exists_local_exponent_of_mulEquiv {α β : ℕ} (hα : 1 ≤ α) (hβ : 1 ≤ β)
    {u₁ u₂ : (ZMod α)ˣ} (hu₁ : u₁ ^ β = 1) (hu₂ : u₂ ^ β = 1)
    (Φ : SplitMetacyclicGroup α β u₁ hu₁ ≃* SplitMetacyclicGroup α β u₂ hu₂)
    {p : ℕ} (hp_mem : p ∈ α.primeFactors) :
    ∃ v : ℕ,
      ZMod.unitsMap (Nat.ordProj_dvd α p) u₁ = (ZMod.unitsMap (Nat.ordProj_dvd α p) u₂) ^ v ∧
      ∀ q ∈ α.primeFactors, q ≠ p →
        (v : ℤ) ≡ (ZMod.cast (Multiplicative.toAdd (Φ (SplitMetacyclicGroup.s α β u₁ hu₁)).right) :
          ℤ) [ZMOD (Nat.gcd
            (orderOf (ZMod.unitsMap (Nat.ordProj_dvd α p) u₂))
            (orderOf (ZMod.unitsMap (Nat.ordProj_dvd α q) u₂)) : ℤ)] := by
  have : NeZero β := ⟨by omega⟩
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hp_dvd_α : p ∣ α := Nat.dvd_of_mem_primeFactors hp_mem
  have he_pos : 1 ≤ α.factorization p := (hp.dvd_iff_one_le_factorization (by omega)).mp hp_dvd_α
  obtain ⟨qb, s₀', h_ord_q_dvd_y₀, hd_dvd_P, hd_pos, hu₁_cast, hd_u₂', hcop_x₀', hs₀',
      hSx₀'_gcd, hw_sq, hw_pow_d, hqₐ, huh⟩ :=
    exists_local_primePow_setup_of_mulEquiv hα hβ hu₁ hu₂ Φ hp_mem
  let P : ℕ := p ^ α.factorization p
  let Q : ℕ := α / P
  let hdvdP : P ∣ α := Nat.ordProj_dvd α p
  let u₁' : (ZMod P)ˣ := ZMod.unitsMap hdvdP u₁
  let u₂' : (ZMod P)ˣ := ZMod.unitsMap hdvdP u₂
  let g₀ := (Φ (SplitMetacyclicGroup.a α β u₁ hu₁)) ^ Q
  let y₀ : ZMod β := Multiplicative.toAdd g₀.right
  let y₁ : ZMod β := Multiplicative.toAdd (Φ (SplitMetacyclicGroup.s α β u₁ hu₁)).right
  obtain ⟨v_int, hv_pow, hv_compat⟩ := exists_zpow_mod_gcd_of_primePow_eqs hp he_pos hd_dvd_P hd_pos
    u₁' u₂' _ _ hu₁_cast hd_u₂' hcop_x₀' hs₀' hSx₀'_gcd hw_sq hw_pow_d hqₐ huh
  let v : ℕ := v_int.natMod (orderOf u₂')
  have hv_pow' : u₁' = u₂' ^ v := by
    have h1 : u₂' ^ v_int = u₂' ^ v := by
      have ho : u₂' ^ orderOf u₂' = 1 := pow_orderOf_eq_one u₂'
      conv_lhs =>
        rw [← Int.emod_add_mul_ediv v_int (orderOf u₂'), zpow_add, zpow_mul, zpow_natCast, ho,
          one_zpow, mul_one]
      have hnn : 0 ≤ v_int % (orderOf u₂' : ℤ) :=
        Int.emod_nonneg _ (Int.natCast_ne_zero.mpr (orderOf_pos u₂').ne')
      rw [← Int.toNat_of_nonneg hnn, zpow_natCast]
      rfl
    exact hv_pow.trans h1
  refine ⟨v, hv_pow', fun q hq hqp ↦ ?_⟩
  have hvo : (v : ℤ) ≡ v_int [ZMOD (orderOf u₂' : ℤ)] := by
    rw [Int.ModEq, Int.emod_eq_emod_iff_emod_sub_eq_zero]
    have hnn : 0 ≤ v_int % (orderOf u₂' : ℤ) :=
      Int.emod_nonneg _ (Int.natCast_ne_zero.mpr (orderOf_pos u₂').ne')
    have hcast : (v : ℤ) = v_int % (orderOf u₂' : ℤ) := Int.toNat_of_nonneg hnn
    rw [hcast]
    have heq : v_int % (orderOf u₂' : ℤ) - v_int =
        (orderOf u₂' : ℤ) * (-(v_int / (orderOf u₂' : ℤ))) := by
      have hdiv := Int.emod_add_mul_ediv v_int (orderOf u₂' : ℤ)
      linarith
    rw [heq, Int.mul_emod_right]
  have hvg : (v : ℤ) ≡ v_int [ZMOD (Nat.gcd (orderOf u₂')
      (orderOf (ZMod.unitsMap (Nat.ordProj_dvd α q) u₂)) : ℤ)] :=
    hvo.of_dvd (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _))
  have hv_q : v_int ≡ (y₁.val : ℤ) [ZMOD (Nat.gcd (orderOf u₂')
      (orderOf (ZMod.unitsMap (Nat.ordProj_dvd α q) u₂)) : ℤ)] := by
    have hg_dvd : (Nat.gcd (orderOf u₂')
        (orderOf (ZMod.unitsMap (Nat.ordProj_dvd α q) u₂)) : ℤ) ∣
        (Nat.gcd (orderOf u₂') y₀.val : ℤ) :=
      Int.ofNat_dvd.mpr (Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
        (dvd_trans (Nat.gcd_dvd_right _ _) (h_ord_q_dvd_y₀ q hq hqp)))
    exact hv_compat.of_dvd hg_dvd
  have hy₁_cast : (ZMod.cast y₁ : ℤ) = (y₁.val : ℤ) := ZMod.cast_eq_val y₁
  rw [hy₁_cast]
  exact hvg.trans hv_q

private lemma zpowers_le_of_mulEquiv_general {α β : ℕ} (hα : 1 ≤ α) (hβ : 1 ≤ β)
    {u₁ u₂ : (ZMod α)ˣ} (hu₁ : u₁ ^ β = 1) (hu₂ : u₂ ^ β = 1)
    (Φ : SplitMetacyclicGroup α β u₁ hu₁ ≃* SplitMetacyclicGroup α β u₂ hu₂) :
    Subgroup.zpowers u₁ ≤ Subgroup.zpowers u₂ := by
  have : NeZero α := ⟨by omega⟩
  have : NeZero β := ⟨by omega⟩
  let y₁_cast : ℤ := ZMod.cast (Multiplicative.toAdd (Φ (SplitMetacyclicGroup.s α β u₁ hu₁)).right)
  have hloc : ∀ p ∈ α.primeFactors,
      ∃ v : ℕ, ZMod.unitsMap (Nat.ordProj_dvd α p) u₁ =
        (ZMod.unitsMap (Nat.ordProj_dvd α p) u₂) ^ v ∧
      ∀ q ∈ α.primeFactors, q ≠ p →
        (v : ℤ) ≡ y₁_cast [ZMOD (Nat.gcd
          (orderOf (ZMod.unitsMap (Nat.ordProj_dvd α p) u₂))
          (orderOf (ZMod.unitsMap (Nat.ordProj_dvd α q) u₂)) : ℤ)] := fun p hp ↦
    exists_local_exponent_of_mulEquiv hα hβ hu₁ hu₂ Φ hp
  let v : ℕ → ℕ := fun p ↦ if hp : p ∈ α.primeFactors then (hloc p hp).choose else 0
  have hv_compat' : ∀ p ∈ α.primeFactors, ∀ q ∈ α.primeFactors,
      v p ≡ v q [MOD Nat.gcd
        (orderOf (ZMod.unitsMap (Nat.ordProj_dvd α p) u₂))
        (orderOf (ZMod.unitsMap (Nat.ordProj_dvd α q) u₂))] := by
    intro p hp q hq
    by_cases hpq : p = q
    · subst hpq; exact Nat.ModEq.refl _
    · have hp_spec : v p = (hloc p hp).choose := by simp only [v, hp, ↓reduceDIte]
      have hq_spec : v q = (hloc q hq).choose := by simp only [v, hq, ↓reduceDIte]
      have h1 : ((v p : ℕ) : ℤ) ≡ y₁_cast [ZMOD (Nat.gcd
          (orderOf (ZMod.unitsMap (Nat.ordProj_dvd α p) u₂))
          (orderOf (ZMod.unitsMap (Nat.ordProj_dvd α q) u₂)) : ℤ)] := by
        rw [hp_spec]
        exact (hloc p hp).choose_spec.2 q hq (fun h ↦ hpq h.symm)
      have h2 : ((v q : ℕ) : ℤ) ≡ y₁_cast [ZMOD (Nat.gcd
          (orderOf (ZMod.unitsMap (Nat.ordProj_dvd α q) u₂))
          (orderOf (ZMod.unitsMap (Nat.ordProj_dvd α p) u₂)) : ℤ)] := by
        rw [hq_spec]
        exact (hloc q hq).choose_spec.2 p hp hpq
      rw [Nat.gcd_comm] at h2
      exact Int.natCast_modEq_iff.mp (h1.trans h2.symm)
  let m : ℕ → ℕ := fun p ↦ orderOf (ZMod.unitsMap (Nat.ordProj_dvd α p) u₂)
  have hm_pos : ∀ p ∈ α.primeFactors, 0 < m p := fun p _ ↦ orderOf_pos _
  obtain ⟨V, hV⟩ := exists_modEq_finset_of_pairwise_gcd v m hm_pos hv_compat'
  have hu₁_eq : u₁ = u₂ ^ V := by
    refine units_eq_of_unitsMap_primeFactors_eq hα fun p hp ↦ ?_
    have hp_spec : ZMod.unitsMap (Nat.ordProj_dvd α p) u₁ =
        (ZMod.unitsMap (Nat.ordProj_dvd α p) u₂) ^ v p := by
      have hv_eq : v p = (hloc p hp).choose := by simp only [v, hp, ↓reduceDIte]
      rw [hv_eq]
      exact (hloc p hp).choose_spec.1
    rw [hp_spec, map_pow]
    have hmod := hV p hp
    have hpow_eq : (ZMod.unitsMap (Nat.ordProj_dvd α p) u₂) ^ v p =
        (ZMod.unitsMap (Nat.ordProj_dvd α p) u₂) ^ V := by
      have ho : (ZMod.unitsMap (Nat.ordProj_dvd α p) u₂) ^ m p = 1 := pow_orderOf_eq_one _
      have hrem : ∀ n : ℕ, (ZMod.unitsMap (Nat.ordProj_dvd α p) u₂) ^ n =
          (ZMod.unitsMap (Nat.ordProj_dvd α p) u₂) ^ (n % m p) := fun n ↦ by
        conv_lhs => rw [← Nat.div_add_mod n (m p), pow_add, pow_mul, ho, one_pow, one_mul]
      rw [hrem (v p), hrem V, hmod.symm]
    exact hpow_eq
  rw [hu₁_eq]
  exact Subgroup.zpowers_le.mpr (Subgroup.pow_mem _ (Subgroup.mem_zpowers u₂) V)

private lemma exists_coprime_exponent_of_zpowers_eq_gsi {α β : ℕ} (hα : 1 ≤ α) (hβ : 1 ≤ β)
    {u₁ u₂ : (ZMod α)ˣ} (hu₁ : u₁ ^ β = 1) (hzp : Subgroup.zpowers u₁ = Subgroup.zpowers u₂) :
    ∃ v : ℕ, Nat.Coprime v β ∧ u₁ ^ v = u₂ := by
  have : NeZero α := ⟨by omega⟩
  have : NeZero β := ⟨by omega⟩
  let d := orderOf u₁
  have hd_dvd_β : d ∣ β := orderOf_dvd_of_pow_eq_one hu₁
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd_β (by omega)
  have : NeZero d := ⟨hd_pos.ne'⟩
  obtain ⟨z₀, hz₀⟩ := Subgroup.mem_zpowers_iff.mp (hzp ▸ Subgroup.mem_zpowers u₂)
  let v₀ : ℕ := z₀.natMod d + d
  have hv₀_pow : u₁ ^ v₀ = u₂ :=
    (zpow_eq_pow_natMod_add_gsi (pow_orderOf_eq_one u₁) z₀).symm.trans hz₀
  obtain ⟨w₀, hw₀⟩ := Subgroup.mem_zpowers_iff.mp (hzp.symm ▸ Subgroup.mem_zpowers u₁)
  let w₁ : ℕ := w₀.natMod d + d
  have hw₁_pow : u₂ ^ w₁ = u₁ := by
    have hd_u₂ : u₂ ^ d = 1 := by
      rw [← hv₀_pow, ← pow_mul, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
    exact (zpow_eq_pow_natMod_add_gsi hd_u₂ w₀).symm.trans hw₀
  have hcop_v₀_d : Nat.Coprime v₀ d := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hdvd_one : Nat.gcd v₀ d ∣ 1 := by
      rcases Nat.eq_zero_or_pos (v₀ * w₁) with h0 | h1_le
      · have hpow1 : u₁ = 1 := by
          have : u₁ ^ (v₀ * w₁) = u₁ := by rw [pow_mul, hv₀_pow, hw₁_pow]
          rwa [h0, pow_zero, eq_comm] at this
        have hd1 : d = 1 := orderOf_eq_one_iff.mpr hpow1
        rw [hd1, Nat.gcd_one_right]
      · have hpow1 : u₁ ^ (v₀ * w₁) = u₁ ^ 1 := by rw [pow_mul, hv₀_pow, hw₁_pow, pow_one]
        have hdvd_vw : d ∣ v₀ * w₁ - 1 :=
          (Nat.modEq_iff_dvd' h1_le).mp (pow_eq_pow_iff_modEq.mp hpow1).symm
        have hg_vw : Nat.gcd v₀ d ∣ v₀ * w₁ := dvd_mul_of_dvd_left (Nat.gcd_dvd_left v₀ d) w₁
        have hg_sub : Nat.gcd v₀ d ∣ v₀ * w₁ - 1 := dvd_trans (Nat.gcd_dvd_right v₀ d) hdvd_vw
        exact (Nat.dvd_add_iff_right hg_sub).mpr (by rw [Nat.sub_add_cancel h1_le]; exact hg_vw)
    exact Nat.dvd_one.mp hdvd_one
  let t : ℕ := ∏ q ∈ β.primeFactors.filter (fun q ↦ ¬ q ∣ v₀), q
  refine ⟨v₀ + d * t, ?_, ?_⟩
  · refine Nat.coprime_of_dvd fun q hq hq_v hq_β ↦ ?_
    by_cases hqv₀ : q ∣ v₀
    · have hqd : ¬ q ∣ d := fun hqd ↦ hq.not_dvd_one (hcop_v₀_d ▸ Nat.dvd_gcd hqv₀ hqd)
      have hqt : ¬ q ∣ t := by
        refine hq.coprime_iff_not_dvd.mp (Nat.Coprime.prod_right fun r hr ↦ ?_)
        simp only [Finset.mem_filter, Nat.mem_primeFactors] at hr
        exact hq.coprime_iff_not_dvd.mpr fun hqr ↦
          hr.2 ((Nat.prime_dvd_prime_iff_eq hq hr.1.1).mp hqr ▸ hqv₀)
      have hqdt : ¬ q ∣ d * t := hq.not_dvd_mul hqd hqt
      exact hqdt ((Nat.dvd_add_right hqv₀).mp hq_v)
    · have hmem : q ∈ β.primeFactors.filter (fun q ↦ ¬ q ∣ v₀) := by
        simp [Nat.mem_primeFactors, hq, hq_β, Nat.ne_of_gt (by omega : 0 < β), hqv₀]
      have hqt : q ∣ t := Finset.dvd_prod_of_mem _ hmem
      have hqdt : q ∣ d * t := dvd_mul_of_dvd_right hqt d
      exact hqv₀ ((Nat.dvd_add_left hqdt).mp hq_v)
  · rw [pow_add, pow_mul, pow_orderOf_eq_one, one_pow, mul_one, hv₀_pow]

private noncomputable def mulEquivOfZpowersEqGsi {α β : ℕ} (hα : 1 ≤ α) (hβ : 1 ≤ β)
    {u₁ u₂ : (ZMod α)ˣ} (hu₁ : u₁ ^ β = 1) {hu₂ : u₂ ^ β = 1}
    (hzp : Subgroup.zpowers u₁ = Subgroup.zpowers u₂) :
    SplitMetacyclicGroup α β u₂ hu₂ ≃* SplitMetacyclicGroup α β u₁ hu₁ := by
  have : NeZero α := ⟨by omega⟩
  have : NeZero β := ⟨by omega⟩
  have hex := exists_coprime_exponent_of_zpowers_eq_gsi hα hβ hu₁ hzp
  let v : ℕ := Classical.choose hex
  have hcop : Nat.Coprime v β := (Classical.choose_spec hex).1
  have hv : u₁ ^ v = u₂ := (Classical.choose_spec hex).2
  let uv : (ZMod β)ˣ := ZMod.unitOfCoprime v hcop
  have huv_val : ((uv : (ZMod β)ˣ) : ZMod β) = (v : ZMod β) := ZMod.coe_unitOfCoprime v hcop
  have hact : ∀ (y : ZMod β) (x : Multiplicative (ZMod α)),
      SplitMetacyclicGroup.action α β u₁ hu₁ (Multiplicative.ofAdd ((uv : ZMod β) * y)) x =
        SplitMetacyclicGroup.action α β u₂ hu₂ (Multiplicative.ofAdd y) x := by
    intro y x
    obtain ⟨j, rfl⟩ := ZMod.intCast_surjective y
    obtain ⟨i, rfl⟩ := Multiplicative.ofAdd.surjective x
    have hmul_cast : (uv : ZMod β) * (j : ZMod β) = (((v : ℤ) * j : ℤ) : ZMod β) := by
      rw [huv_val]; push_cast; rfl
    rw [hmul_cast, SplitMetacyclicGroup.action_ofAdd_intCast,
      SplitMetacyclicGroup.action_ofAdd_intCast]
    congr 2
    rw [zpow_mul, zpow_natCast, hv]
  exact
    { toFun := fun g ↦ ⟨g.left, Multiplicative.ofAdd ((uv : ZMod β) * Multiplicative.toAdd g.right)⟩
      invFun := fun g ↦
        ⟨g.left,
          Multiplicative.ofAdd (((uv⁻¹ : (ZMod β)ˣ) : ZMod β) * Multiplicative.toAdd g.right)⟩
      left_inv := fun g ↦ by
        apply SemidirectProduct.ext
        · rfl
        · apply Multiplicative.toAdd.injective
          simp only [toAdd_ofAdd, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
            one_mul]
      right_inv := fun g ↦ by
        apply SemidirectProduct.ext
        · rfl
        · apply Multiplicative.toAdd.injective
          simp only [toAdd_ofAdd, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
            one_mul]
      map_mul' := fun g₁ g₂ ↦ by
        apply SemidirectProduct.ext
        · simp only [SemidirectProduct.mul_left]
          rw [hact, ofAdd_toAdd]
        · apply Multiplicative.toAdd.injective
          simp only [SemidirectProduct.mul_right, toAdd_mul, toAdd_ofAdd, mul_add] }

/-- **Repaired Fact 2.3 on `SplitMetacyclicGroup`** (`arXiv:2512.24546`, Section 2,
`fac:split-meta-iso`): for arbitrary integers $\alpha, \beta \ge 1$ and units
$u_1, u_2 \in (\mathbb{Z}/\alpha\mathbb{Z})^\times$ satisfying $u_1^\beta = u_2^\beta = 1$,
$$M(\alpha, \beta, u_1) \simeq M(\alpha, \beta, u_2) \iff
  \langle u_1 \rangle = \langle u_2 \rangle \text{ inside }
  (\mathbb{Z}/\alpha\mathbb{Z})^\times.$$ -/
theorem splitMetacyclicGroup_mulEquiv_iff {α β : ℕ} (hα : 1 ≤ α) (hβ : 1 ≤ β)
    {u₁ u₂ : (ZMod α)ˣ} (hu₁ : u₁ ^ β = 1) (hu₂ : u₂ ^ β = 1) :
    Nonempty (SplitMetacyclicGroup α β u₁ hu₁ ≃* SplitMetacyclicGroup α β u₂ hu₂) ↔
      Subgroup.zpowers u₁ = Subgroup.zpowers u₂ :=
  ⟨fun ⟨Φ⟩ ↦ le_antisymm
      (zpowers_le_of_mulEquiv_general hα hβ hu₁ hu₂ Φ)
      (zpowers_le_of_mulEquiv_general hα hβ hu₂ hu₁ Φ.symm),
    fun hzp ↦ ⟨(mulEquivOfZpowersEqGsi hα hβ hu₁ hzp).symm⟩⟩

/-- **Repaired Fact 2.3 on `GeneralSplitPresentation`** (`arXiv:2512.24546`, Section 2,
`fac:split-meta-iso`): for integers $\alpha, \beta \ge 1$ and integers $\gamma_1, \gamma_2$
satisfying the consistency condition $\gamma_1^\beta \equiv \gamma_2^\beta \equiv 1 \pmod{\alpha}$,
$$G(\alpha, \beta, \gamma_1) \simeq G(\alpha, \beta, \gamma_2) \iff
  \langle \gamma_1 \bmod \alpha \rangle = \langle \gamma_2 \bmod \alpha \rangle
  \text{ as subgroups of } (\mathbb{Z}/\alpha\mathbb{Z})^\times.$$ -/
theorem generalSplit_mulEquiv_iff {α β : ℕ} (hα : 1 ≤ α) (hβ : 1 ≤ β) {γ₁ γ₂ : ℤ}
    (hγ₁ : (γ₁ : ZMod α) ^ β = 1) (hγ₂ : (γ₂ : ZMod α) ^ β = 1) :
    Nonempty (GeneralSplitPresentation α β γ₁ ≃* GeneralSplitPresentation α β γ₂) ↔
      Subgroup.zpowers (generalSplitUnit hβ hγ₁) = Subgroup.zpowers (generalSplitUnit hβ hγ₂) := by
  let e₁ := generalSplitMulEquiv hα hβ hγ₁
  let e₂ := generalSplitMulEquiv hα hβ hγ₂
  have hiff :
      Nonempty (GeneralSplitPresentation α β γ₁ ≃* GeneralSplitPresentation α β γ₂) ↔
        Nonempty (SplitMetacyclicGroup α β (generalSplitUnit hβ hγ₁)
            (generalSplitUnit_pow hβ hγ₁) ≃*
          SplitMetacyclicGroup α β (generalSplitUnit hβ hγ₂)
            (generalSplitUnit_pow hβ hγ₂)) :=
    ⟨fun ⟨φ⟩ ↦ ⟨(e₁.symm.trans φ).trans e₂⟩, fun ⟨ψ⟩ ↦ ⟨(e₁.trans ψ).trans e₂.symm⟩⟩
  rw [hiff]
  exact splitMetacyclicGroup_mulEquiv_iff hα hβ
    (generalSplitUnit_pow hβ hγ₁) (generalSplitUnit_pow hβ hγ₂)

end Papers.arxiv_2512_24546
