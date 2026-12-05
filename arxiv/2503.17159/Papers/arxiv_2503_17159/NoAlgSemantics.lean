module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonte Deakin and Ian Shillito,
   "Bi-intuitionistic logics through the abstract algebraic logic lens", arXiv:2503.17159v1
   (DeakinShillito.tex), https://arxiv.org/abs/2503.17159.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.Logic.AlgebraicLogic.Basic
public import Papers.arxiv_2503_17159.Kripke
public import Papers.arxiv_2503_17159.StrongAlg
public import Papers.arxiv_2503_17159.WeakEquiv

import TauCeti.ModelTheory.Term.Substitution

/-!
# Non-Existence of Algebraic Semantics for `wBIL` over Bi-Heyting Algebras

This module proves that weak bi-intuitionistic logic `wBIL` admits no algebraic semantics
`τ(x)` with respect to the variety `biHeytingClass` of bi-Heyting algebras. Given a Kripke
model `M`, a world `w₀ : M.World`, and `n : ℕ`, we construct the zig-zag model `xmasLightsM`
from `2n + 1` copies of `M` joined alternately at `w₀` and topped by an extra world `center`,
show that `(w₀, 0)` in `xmasLightsM` is `2n`-bisimilar to `w₀` in `M`, combine the
Blok–Rebagliato / Moraschini substitution property with equational-versus-weak-interderivability
over `biHeytingClass`, and deduce a contradiction using `(n + 1)`-step zig-zag reachability from
`center` to `(w₀, 0)`.

## Main declarations

- `Papers.arxiv_2503_17159.XmasWorld`, `Papers.arxiv_2503_17159.xmasLe`,
  `Papers.arxiv_2503_17159.xmasLe_refl`, `Papers.arxiv_2503_17159.xmasLe_trans`,
  `Papers.arxiv_2503_17159.xmasPreorder`, `Papers.arxiv_2503_17159.xmasLe_least_preorder`,
  `Papers.arxiv_2503_17159.xmasValSet`, `Papers.arxiv_2503_17159.xmasLightsM`:
  zig-zag Kripke model `M^n_{w₀}` on `2n + 1` copies of `M` plus `center`.
- `Papers.arxiv_2503_17159.xmasLightsM_nbisim_of_add_le`,
  `Papers.arxiv_2503_17159.xmasLightsM_nbisim`: sharp depth-invariant `NBisim` bound and
  `2n`-bisimilarity between `M, w₀` and `M^n_{w₀}, (w₀, 0)`.
- `Papers.arxiv_2503_17159.hasAlgSemantics_subst_interderivable`,
  `Papers.arxiv_2503_17159.hasAlgSemantics_subst_entails`,
  `Papers.arxiv_2503_17159.hasAlgSemantics_wBIL_dnIter_imp`: Blok–Rebagliato / Moraschini
  contextual replacement for `τ`-algebraic semantics and its `dnIter`-implication specialization.
- `Papers.arxiv_2503_17159.biHeytingClass_eq_iff_wBIHPrv_interderivable`,
  `Papers.arxiv_2503_17159.biHeytingClass_eq_iff_wBIL_interderivable`: equivalence between
  equational validity in `biHeytingClass` and `wBIL`-interderivability.
- `Papers.arxiv_2503_17159.xmasLightsM_zigzag_center`,
  `Papers.arxiv_2503_17159.xmasLightsM_zigzagIter_even`,
  `Papers.arxiv_2503_17159.xmasLightsM_zigzagIter_center`,
  `Papers.arxiv_2503_17159.exists_invalid_tau_of_hasAlgSemantics_wBIL`,
  `Papers.arxiv_2503_17159.not_hasAlgSemantics_wBIL_biHeytingClass`: zig-zag reachability from
  `center` to `(w₀, 0)`, existence of a non-valid equation in `τ`, and impossibility of an
  algebraic semantics for `wBIL` over `biHeytingClass`.

## Source correspondence

- `DeakinShillito.tex` (`arXiv:2503.17159v1`, Subsec. 4.4):
  - `\label{def:modelconstruction}`: `Papers.arxiv_2503_17159.XmasWorld`,
    `Papers.arxiv_2503_17159.xmasLe`, `Papers.arxiv_2503_17159.xmasPreorder`,
    `Papers.arxiv_2503_17159.xmasLe_least_preorder`, `Papers.arxiv_2503_17159.xmasValSet`,
    `Papers.arxiv_2503_17159.xmasLightsM`.
  - `\label{lem:constructionbisim}`: `Papers.arxiv_2503_17159.xmasLightsM_nbisim_of_add_le`,
    `Papers.arxiv_2503_17159.xmasLightsM_nbisim`.
  - `\label{lem:prop33}`: `Papers.arxiv_2503_17159.hasAlgSemantics_subst_interderivable`,
    `Papers.arxiv_2503_17159.hasAlgSemantics_subst_entails`,
    `Papers.arxiv_2503_17159.hasAlgSemantics_wBIL_dnIter_imp`.
  - `\label{lem:tommolem}`:
    `Papers.arxiv_2503_17159.biHeytingClass_eq_iff_wBIHPrv_interderivable`,
    `Papers.arxiv_2503_17159.biHeytingClass_eq_iff_wBIL_interderivable`.
  - `\label{thm:notcompletealgebraiccounterpart}`:
    `Papers.arxiv_2503_17159.xmasLightsM_zigzagIter_center`,
    `Papers.arxiv_2503_17159.exists_invalid_tau_of_hasAlgSemantics_wBIL`,
    `Papers.arxiv_2503_17159.not_hasAlgSemantics_wBIL_biHeytingClass`.

## Formalization Notes

- In `DeakinShillito.tex` (`arXiv:2503.17159v1`, line 2016),
  `\leq' \supseteq \bigcup_{0 \leq i \leq n} \leq_i` is a minor typo for
  `\leq' \supseteq \bigcup_{0 \leq i \leq 2n} \leq_i`, matching lines 2014 and 2018 and the
  accompanying diagram.
- In the same TeX source (line 2164), `$(\neg\wneg)^n(\epsilon(x) \to \delta(x))$` is a minor
  typo for `$(\neg\wneg)^{n+1}(\epsilon(x) \to \delta(x))$`, matching lines 2159, 2165, and 2167.
-/

public section

universe u v w

open FirstOrder FirstOrder.Language
open CategoryTheory (Bundled)

namespace Papers.arxiv_2503_17159

/-! ### 1. The Zig-Zag Kripke Model `xmasLightsM` -/

section XmasLightsModel

/-- Worlds of the zig-zag model `xmasLightsM M w₀ n`: either the apex `center` (`c`) or a tagged
copy `copy k x` (`(x, k)`) for `k : Fin (2 * n + 1)` and `x : M.World`. -/
inductive XmasWorld (M : KripkeModel.{w}) (n : ℕ) : Type w
  /-- Distinguished apex world `c`. -/
  | center : XmasWorld M n
  /-- World `(x, k)` in copy `k` of `M`. -/
  | copy (k : Fin (2 * n + 1)) (x : M.World) : XmasWorld M n

/-- Closed-form preorder relation on `XmasWorld M n` relative to `w₀ : M.World`: within-copy
accessibility `≤_k`, zig-zag bridges `(x, k) ≤ (y, k ± 1)` for even `k` when `x ≤ w₀ ≤ y`, and
`(x, 2 * n) ≤ center` when `x ≤ w₀`. -/
def xmasLe (M : KripkeModel.{w}) (w₀ : M.World) (n : ℕ) :
    XmasWorld M n → XmasWorld M n → Prop
  | .center, .center => True
  | .center, .copy _ _ => False
  | .copy k x, .center => k.val = 2 * n ∧ x ≤ w₀
  | .copy k₁ x, .copy k₂ y =>
      (k₁ = k₂ ∧ x ≤ y) ∨
        (Even k₁.val ∧ (k₂.val = k₁.val + 1 ∨ k₁.val = k₂.val + 1) ∧ x ≤ w₀ ∧ w₀ ≤ y)

/-- Definitional equality for `xmasLe`. -/
theorem xmasLe_def (M : KripkeModel.{w}) (w₀ : M.World) (n : ℕ) (u v : XmasWorld M n) :
    xmasLe M w₀ n u v =
      (match u, v with
      | .center, .center => True
      | .center, .copy _ _ => False
      | .copy k x, .center => k.val = 2 * n ∧ x ≤ w₀
      | .copy k₁ x, .copy k₂ y =>
          (k₁ = k₂ ∧ x ≤ y) ∨
            (Even k₁.val ∧ (k₂.val = k₁.val + 1 ∨ k₁.val = k₂.val + 1) ∧ x ≤ w₀ ∧ w₀ ≤ y)) := by
  rfl

@[simp, grind =] theorem xmasLe_center_center (M : KripkeModel.{w}) (w₀ : M.World) (n : ℕ) :
    xmasLe M w₀ n .center .center ↔ True := by simp [xmasLe_def]

@[simp, grind =] theorem xmasLe_center_copy (M : KripkeModel.{w}) (w₀ : M.World) (n : ℕ)
    (k : Fin (2 * n + 1)) (x : M.World) :
    xmasLe M w₀ n .center (.copy k x) ↔ False := by simp [xmasLe_def]

@[simp, grind =] theorem xmasLe_copy_center (M : KripkeModel.{w}) (w₀ : M.World) (n : ℕ)
    (k : Fin (2 * n + 1)) (x : M.World) :
    xmasLe M w₀ n (.copy k x) .center ↔ k.val = 2 * n ∧ x ≤ w₀ := by simp [xmasLe_def]

@[simp, grind =] theorem xmasLe_copy_copy (M : KripkeModel.{w}) (w₀ : M.World) (n : ℕ)
    (k₁ k₂ : Fin (2 * n + 1)) (x y : M.World) :
    xmasLe M w₀ n (.copy k₁ x) (.copy k₂ y) ↔
      (k₁ = k₂ ∧ x ≤ y) ∨
        (Even k₁.val ∧ (k₂.val = k₁.val + 1 ∨ k₁.val = k₂.val + 1) ∧ x ≤ w₀ ∧ w₀ ≤ y) := by
  simp [xmasLe_def]

/-- Reflexivity of `xmasLe`. -/
theorem xmasLe_refl (M : KripkeModel.{w}) (w₀ : M.World) (n : ℕ) (u : XmasWorld M n) :
    xmasLe M w₀ n u u := by
  cases u with
  | center => simp
  | copy k x => exact Or.inl ⟨rfl, le_rfl⟩

private lemma even_ne_add_one {a b : ℕ} (ha : Even a) (hb : Even b)
    (hab : b = a + 1 ∨ a = b + 1) : False := by
  rcases ha with ⟨j₁, hj₁⟩
  rcases hb with ⟨j₂, hj₂⟩
  omega

/-- Transitivity of `xmasLe`. -/
theorem xmasLe_trans (M : KripkeModel.{w}) (w₀ : M.World) (n : ℕ) {u v t : XmasWorld M n}
    (h₁ : xmasLe M w₀ n u v) (h₂ : xmasLe M w₀ n v t) : xmasLe M w₀ n u t := by
  cases u with
  | center =>
    cases v with
    | center => exact h₂
    | copy _ _ => simp at h₁
  | copy k₁ x =>
    cases v with
    | center =>
      cases t with
      | center => exact h₁
      | copy _ _ => simp at h₂
    | copy k₂ y =>
      cases t with
      | center =>
        rw [xmasLe_copy_center] at h₂ ⊢
        rw [xmasLe_copy_copy] at h₁
        rcases h₁ with ⟨rfl, hxy⟩ | ⟨hk₁, hstep, _, _⟩
        · exact ⟨h₂.1, hxy.trans h₂.2⟩
        · have hk₂ : Even k₂.val := by rw [h₂.1]; exact ⟨n, by omega⟩
          exact False.elim (even_ne_add_one hk₁ hk₂ hstep)
      | copy k₃ z =>
        rw [xmasLe_copy_copy] at h₁ h₂ ⊢
        rcases h₁ with ⟨rfl, hxy⟩ | ⟨hk₁, hstep₁, hxw, hwy⟩
        · rcases h₂ with ⟨rfl, hyz⟩ | ⟨hk₂, hstep₂, hyw, hwz⟩
          · exact Or.inl ⟨rfl, hxy.trans hyz⟩
          · exact Or.inr ⟨hk₂, hstep₂, hxy.trans hyw, hwz⟩
        · rcases h₂ with ⟨rfl, hyz⟩ | ⟨hk₂, hstep₂, _, _⟩
          · exact Or.inr ⟨hk₁, hstep₁, hxw, hwy.trans hyz⟩
          · exact False.elim (even_ne_add_one hk₁ hk₂ hstep₁)

/-- `Preorder` structure on `XmasWorld M n` induced by `xmasLe M w₀ n`. -/
@[instance_reducible, expose]
def xmasPreorder (M : KripkeModel.{w}) (w₀ : M.World) (n : ℕ) : Preorder (XmasWorld M n) where
  le := xmasLe M w₀ n
  le_refl := xmasLe_refl M w₀ n
  le_trans _ _ _ h₁ h₂ := xmasLe_trans M w₀ n h₁ h₂

/-- Within-copy monotonicity is contained in `xmasLe`. -/
theorem xmasLe_copy_of_le (M : KripkeModel.{w}) (w₀ : M.World) (n : ℕ)
    (k : Fin (2 * n + 1)) {x y : M.World} (hxy : x ≤ y) :
    xmasLe M w₀ n (.copy k x) (.copy k y) :=
  (xmasLe_copy_copy M w₀ n k k x y).mpr (Or.inl ⟨rfl, hxy⟩)

/-- Zig-zag bridge steps at `w₀` are contained in `xmasLe`. -/
theorem xmasLe_zig (M : KripkeModel.{w}) (w₀ : M.World) (n : ℕ)
    (k₁ k₂ : Fin (2 * n + 1)) (hk₁ : Even k₁.val)
    (hstep : k₂.val = k₁.val + 1 ∨ k₁.val = k₂.val + 1) :
    xmasLe M w₀ n (.copy k₁ w₀) (.copy k₂ w₀) :=
  (xmasLe_copy_copy M w₀ n k₁ k₂ w₀ w₀).mpr (Or.inr ⟨hk₁, hstep, le_rfl, le_rfl⟩)

/-- The top bridge `(w₀, 2 * n) ≤ center` is contained in `xmasLe`. -/
theorem xmasLe_to_center (M : KripkeModel.{w}) (w₀ : M.World) (n : ℕ) :
    xmasLe M w₀ n (.copy ⟨2 * n, Nat.lt_succ_self (2 * n)⟩ w₀) .center :=
  (xmasLe_copy_center M w₀ n ⟨2 * n, Nat.lt_succ_self (2 * n)⟩ w₀).mpr ⟨rfl, le_rfl⟩

/-- `xmasLe M w₀ n` is the least reflexive, transitive relation on `XmasWorld M n` containing
within-copy accessibility `≤_k`, the zig-zag steps `(w₀, k) ≤ (w₀, k ± 1)` for even `k`, and
`(w₀, 2 * n) ≤ center`. -/
theorem xmasLe_least_preorder (M : KripkeModel.{w}) (w₀ : M.World) (n : ℕ)
    (R : XmasWorld M n → XmasWorld M n → Prop)
    (hrefl : ∀ u, R u u)
    (htrans : ∀ {u v t}, R u v → R v t → R u t)
    (hcopy : ∀ (k : Fin (2 * n + 1)) {x y : M.World}, x ≤ y → R (.copy k x) (.copy k y))
    (hzig : ∀ (k₁ k₂ : Fin (2 * n + 1)), Even k₁.val →
      (k₂.val = k₁.val + 1 ∨ k₁.val = k₂.val + 1) → R (.copy k₁ w₀) (.copy k₂ w₀))
    (hcenter : R (.copy ⟨2 * n, Nat.lt_succ_self (2 * n)⟩ w₀) .center) :
    ∀ ⦃u v : XmasWorld M n⦄, xmasLe M w₀ n u v → R u v := by
  intro u v huv
  cases u with
  | center =>
    cases v with
    | center => exact hrefl .center
    | copy _ _ => simp at huv
  | copy k₁ x =>
    cases v with
    | center =>
      rw [xmasLe_copy_center] at huv
      have hk : k₁ = ⟨2 * n, Nat.lt_succ_self (2 * n)⟩ := Fin.ext huv.1
      subst hk
      exact htrans (hcopy _ huv.2) hcenter
    | copy k₂ y =>
      rw [xmasLe_copy_copy] at huv
      rcases huv with ⟨rfl, hxy⟩ | ⟨hk₁, hstep, hxw, hwy⟩
      · exact hcopy k₁ hxy
      · exact htrans (hcopy k₁ hxw) (htrans (hzig k₁ k₂ hk₁ hstep) (hcopy k₂ hwy))

/-- Propositional valuation predicate on `XmasWorld M n`: true on `center`, and matching
`x ∈ M.val p` on every copy `(x, k)`. -/
def xmasValPred (M : KripkeModel.{w}) (n : ℕ) (p : ℕ) : XmasWorld M n → Prop
  | .center => True
  | .copy _ x => x ∈ M.val p

/-- Definitional equality for `xmasValPred`. -/
theorem xmasValPred_def (M : KripkeModel.{w}) (n : ℕ) (p : ℕ) (u : XmasWorld M n) :
    xmasValPred M n p u =
      (match u with | .center => True | .copy _ x => x ∈ M.val p) := by rfl

@[simp, grind =] theorem xmasValPred_center (M : KripkeModel.{w}) (n p : ℕ) :
    xmasValPred M n p .center ↔ True := by simp [xmasValPred_def]

@[simp, grind =] theorem xmasValPred_copy (M : KripkeModel.{w}) (n p : ℕ)
    (k : Fin (2 * n + 1)) (x : M.World) :
    xmasValPred M n p (.copy k x) ↔ x ∈ M.val p := by simp [xmasValPred_def]

/-- Propositional valuation set on `XmasWorld M n`. -/
def xmasValSet (M : KripkeModel.{w}) (n : ℕ) (p : ℕ) : Set (XmasWorld M n) :=
  {u : XmasWorld M n | xmasValPred M n p u}

/-- Definitional equality for `xmasValSet`. -/
theorem xmasValSet_def (M : KripkeModel.{w}) (n : ℕ) (p : ℕ) :
    xmasValSet M n p = {u : XmasWorld M n | xmasValPred M n p u} := by rfl

@[simp] theorem mem_xmasValSet_center (M : KripkeModel.{w}) (n p : ℕ) :
    XmasWorld.center ∈ xmasValSet M n p := by simp [xmasValSet_def]

@[simp, grind =] theorem mem_xmasValSet_copy (M : KripkeModel.{w}) (n p : ℕ)
    (k : Fin (2 * n + 1)) (x : M.World) :
    XmasWorld.copy k x ∈ xmasValSet M n p ↔ x ∈ M.val p := by simp [xmasValSet_def]

/-- Persistence of `xmasValSet` under `xmasLe`. -/
theorem xmasValSet_mono (M : KripkeModel.{w}) (w₀ : M.World) (n p : ℕ)
    {u v : XmasWorld M n} (hle : xmasLe M w₀ n u v) (hu : u ∈ xmasValSet M n p) :
    v ∈ xmasValSet M n p := by
  cases u with
  | center =>
    cases v with
    | center => simp
    | copy _ _ => simp at hle
  | copy k₁ x =>
    cases v with
    | center => simp
    | copy k₂ y =>
      rw [mem_xmasValSet_copy] at hu ⊢
      rw [xmasLe_copy_copy] at hle
      rcases hle with ⟨_, hxy⟩ | ⟨_, _, hxw, hwy⟩
      · exact (M.val p).upper hxy hu
      · exact (M.val p).upper (hxw.trans hwy) hu

/-- The zig-zag Kripke model `M^n_{w₀}` (`xmasLightsM M w₀ n`) built from `2n + 1` copies of `M`
joined alternately at `w₀` and topped by `center` (`c`), where every atom holds at `center`. -/
@[expose] def xmasLightsM (M : KripkeModel.{w}) (w₀ : M.World) (n : ℕ) : KripkeModel.{w} :=
  let _ := xmasPreorder M w₀ n
  { World := XmasWorld M n
    preorder := xmasPreorder M w₀ n
    val p := ⟨xmasValSet M n p, fun _ _ hle hu ↦ xmasValSet_mono M w₀ n p hle hu⟩ }

/-- Definitional equality for `xmasLightsM`. -/
theorem xmasLightsM_def (M : KripkeModel.{w}) (w₀ : M.World) (n : ℕ) :
    xmasLightsM M w₀ n =
      (let _ := xmasPreorder M w₀ n
       { World := XmasWorld M n
         preorder := xmasPreorder M w₀ n
         val p := ⟨xmasValSet M n p, fun _ _ hle hu ↦ xmasValSet_mono M w₀ n p hle hu⟩ }) := by
  rfl

@[simp, grind =] theorem xmasLightsM_le_iff (M : KripkeModel.{w}) (w₀ : M.World) (n : ℕ)
    {u v : (xmasLightsM M w₀ n).World} :
    u ≤ v ↔ xmasLe M w₀ n u v := by rfl

@[simp, grind =] theorem mem_xmasLightsM_val (M : KripkeModel.{w}) (w₀ : M.World) (n p : ℕ)
    (u : (xmasLightsM M w₀ n).World) :
    u ∈ (xmasLightsM M w₀ n).val p ↔ xmasValPred M n p u := by rfl

end XmasLightsModel

/-! ### 2. `2n`-Bisimilarity Between `M, w₀` and `M^n_{w₀}, (w₀, 0)` -/

section ConstructionBisim

/-- Sharp depth-invariant bisimilarity in `xmasLightsM M w₀ n`: whenever `k.val + m ≤ 2 * n`,
`x` in `M` is `m`-bisimilar to `(x, k)` in `xmasLightsM M w₀ n`. -/
theorem xmasLightsM_nbisim_of_add_le (M : KripkeModel.{w}) (w₀ : M.World) (n m : ℕ) :
    ∀ (k : Fin (2 * n + 1)) (x : M.World), k.val + m ≤ 2 * n →
      M.NBisim (xmasLightsM M w₀ n) m x (XmasWorld.copy k x) := by
  induction m with
  | zero =>
    intro k x _ p
    let u : (xmasLightsM M w₀ n).World := XmasWorld.copy k x
    change x ∈ M.val p ↔ u ∈ (xmasLightsM M w₀ n).val p
    rw [mem_xmasLightsM_val]
    exact (xmasValPred_copy M n p k x).symm
  | succ m ih =>
    intro k x hk
    let u : (xmasLightsM M w₀ n).World := XmasWorld.copy k x
    change M.NBisim (xmasLightsM M w₀ n) (m + 1) x u
    rw [KripkeModel.NBisim_succ]
    refine ⟨fun p ↦ ?_, ?_, ?_, ?_, ?_⟩
    · rw [mem_xmasLightsM_val]
      exact (xmasValPred_copy M n p k x).symm
    · intro v₁ hv₁
      let v₂ : (xmasLightsM M w₀ n).World := XmasWorld.copy k v₁
      refine ⟨v₂, ?_, ih k v₁ (by omega)⟩
      exact (xmasLightsM_le_iff M w₀ n).mpr (xmasLe_copy_of_le M w₀ n k hv₁)
    · intro v₁ hv₁
      let v₂ : (xmasLightsM M w₀ n).World := XmasWorld.copy k v₁
      refine ⟨v₂, ?_, ih k v₁ (by omega)⟩
      exact (xmasLightsM_le_iff M w₀ n).mpr (xmasLe_copy_of_le M w₀ n k hv₁)
    · intro v₂ hv₂
      rw [xmasLightsM_le_iff] at hv₂
      cases v₂ with
      | center =>
        change xmasLe M w₀ n .center (.copy k x) at hv₂
        simp at hv₂
      | copy k' y =>
        change xmasLe M w₀ n (.copy k' y) (.copy k x) at hv₂
        rw [xmasLe_copy_copy] at hv₂
        rcases hv₂ with ⟨hk_eq, hyx⟩ | ⟨_, hstep, hyw, hwx⟩
        · exact ⟨y, hyx, ih k' y (by omega)⟩
        · exact ⟨y, hyw.trans hwx, ih k' y (by omega)⟩
    · intro v₂ hv₂
      rw [xmasLightsM_le_iff] at hv₂
      cases v₂ with
      | center =>
        change xmasLe M w₀ n (.copy k x) .center at hv₂
        rw [xmasLe_copy_center] at hv₂
        omega
      | copy k' y =>
        change xmasLe M w₀ n (.copy k x) (.copy k' y) at hv₂
        rw [xmasLe_copy_copy] at hv₂
        rcases hv₂ with ⟨hk_eq, hxy⟩ | ⟨_, hstep, hxw, hwy⟩
        · exact ⟨y, hxy, ih k' y (by omega)⟩
        · exact ⟨y, hxw.trans hwy, ih k' y (by omega)⟩

/-- World `w₀` in `M` and `(w₀, 0)` in `xmasLightsM M w₀ n` are `2n`-bisimilar. -/
theorem xmasLightsM_nbisim (M : KripkeModel.{w}) (w₀ : M.World) (n : ℕ) :
    M.NBisim (xmasLightsM M w₀ n) (2 * n) w₀ (XmasWorld.copy ⟨0, Nat.succ_pos _⟩ w₀) :=
  xmasLightsM_nbisim_of_add_le M w₀ n (2 * n) ⟨0, Nat.succ_pos _⟩ w₀ (by simp)

end ConstructionBisim

/-! ### 3. Blok–Rebagliato / Moraschini Substitution Lemma -/

section Prop33

/-- Contextual replacement under `τ(x)`-algebraic semantics: if `HasAlgSemantics S K τ` and
`(ε, δ) ∈ τ`, then `{x, φ[q ↦ ε(x)]}` and `{x, φ[q ↦ δ(x)]}` are `S`-interderivable. -/
theorem hasAlgSemantics_subst_interderivable {L : Language.{u, v}} {S : SententialLogic L}
    {K : Set (Bundled.{w} L.Structure)} {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))}
    (hsem : HasAlgSemantics S K τ) {ε δ : L.Term (Fin 1)} (hmem : (ε, δ) ∈ τ)
    (φ : L.Term ℕ) (x q : ℕ) :
    let σ₁ : ℕ → L.Term ℕ := Function.update Term.var q (ε.subst (fun _ ↦ .var x))
    let σ₂ : ℕ → L.Term ℕ := Function.update Term.var q (δ.subst (fun _ ↦ .var x))
    S.Interderivable {.var x, φ.subst σ₁} {.var x, φ.subst σ₂} :=
  hsem.subst_congr hmem x q φ

/-- Entailment form of contextual replacement under `τ(x)`-algebraic semantics: both
`{x, φ[q ↦ ε(x)]} ⊢_S φ[q ↦ δ(x)]` and `{x, φ[q ↦ δ(x)]} ⊢_S φ[q ↦ ε(x)]` hold. -/
theorem hasAlgSemantics_subst_entails {L : Language.{u, v}} {S : SententialLogic L}
    {K : Set (Bundled.{w} L.Structure)} {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))}
    (hsem : HasAlgSemantics S K τ) {ε δ : L.Term (Fin 1)} (hmem : (ε, δ) ∈ τ)
    (φ : L.Term ℕ) (x q : ℕ) :
    let σ₁ : ℕ → L.Term ℕ := Function.update Term.var q (ε.subst (fun _ ↦ .var x))
    let σ₂ : ℕ → L.Term ℕ := Function.update Term.var q (δ.subst (fun _ ↦ .var x))
    S.entails {.var x, φ.subst σ₁} (φ.subst σ₂) ∧
      S.entails {.var x, φ.subst σ₂} (φ.subst σ₁) := by
  have hinter := hasAlgSemantics_subst_interderivable hsem hmem φ x q
  exact ⟨hinter.1 _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)),
    hinter.2 _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩

private lemma subst_oneVar_update_fresh {α β : biIntLang.Term (Fin 1)} {x q : ℕ}
    (hxq : x ≠ q) :
    (α.subst (fun _ : Fin 1 ↦ BiIntFormula.var x)).subst
        (Function.update Term.var q (β.subst (fun _ : Fin 1 ↦ BiIntFormula.var x))) =
      α.subst (fun _ : Fin 1 ↦ BiIntFormula.var x) := by
  rw [Term.subst_subst]
  congr 1
  funext _
  change Function.update Term.var q (β.subst (fun _ : Fin 1 ↦ BiIntFormula.var x)) x =
    BiIntFormula.var x
  rw [Function.update_of_ne hxq, BiIntFormula.var_def]

/-- Capture-free specialization of contextual replacement for `wBIL` used in the impossibility
proof: for any `(ε, δ) ∈ τ` under `HasAlgSemantics wBIL K τ`, variable `x : ℕ`, and `m : ℕ`,
`x, (¬~)^m (δ(x) → δ(x)) ⊢_{wBIL} (¬~)^m (ε(x) → δ(x))` and likewise with `ε, δ` swapped. -/
theorem hasAlgSemantics_wBIL_dnIter_imp {K : Set (Bundled.{w} biIntLang.Structure)}
    {τ : Set (biIntLang.Term (Fin 1) × biIntLang.Term (Fin 1))}
    (hsem : HasAlgSemantics wBIL K τ) {ε δ : biIntLang.Term (Fin 1)} (hmem : (ε, δ) ∈ τ)
    (m x : ℕ) :
    let εx : BiIntFormula := ε.subst (fun _ ↦ BiIntFormula.var x)
    let δx : BiIntFormula := δ.subst (fun _ ↦ BiIntFormula.var x)
    wBIL.entails {BiIntFormula.var x, BiIntFormula.dnIter m (δx.imp δx)}
      (BiIntFormula.dnIter m (εx.imp δx)) ∧
    wBIL.entails {BiIntFormula.var x, BiIntFormula.dnIter m (εx.imp εx)}
      (BiIntFormula.dnIter m (δx.imp εx)) := by
  dsimp only
  let q : ℕ := x + 1
  have hxq : x ≠ q := Nat.ne_of_lt (Nat.lt_succ_self x)
  let εx : BiIntFormula := ε.subst (fun _ ↦ Term.var x)
  let δx : BiIntFormula := δ.subst (fun _ ↦ Term.var x)
  constructor
  · let φ₁ : BiIntFormula := BiIntFormula.dnIter m ((BiIntFormula.var q).imp δx)
    have h := (hasAlgSemantics_subst_entails hsem hmem φ₁ x q).2
    have hdx₁ : δx.subst (Function.update Term.var q εx) = δx :=
      subst_oneVar_update_fresh hxq
    have hdx₂ : δx.subst (Function.update Term.var q δx) = δx :=
      subst_oneVar_update_fresh hxq
    have hsub₁ : φ₁.subst (Function.update Term.var q εx) = BiIntFormula.dnIter m (εx.imp δx) := by
      simp only [φ₁, BiIntFormula.subst_dnIter, BiIntFormula.subst_imp, BiIntFormula.subst_var,
        Function.update_self, hdx₁]
    have hsub₂ : φ₁.subst (Function.update Term.var q δx) = BiIntFormula.dnIter m (δx.imp δx) := by
      simp only [φ₁, BiIntFormula.subst_dnIter, BiIntFormula.subst_imp, BiIntFormula.subst_var,
        Function.update_self, hdx₂]
    change wBIL.entails {Term.var x, φ₁.subst (Function.update Term.var q δx)}
      (φ₁.subst (Function.update Term.var q εx)) at h
    rw [hsub₁, hsub₂] at h
    exact h
  · let φ₂ : BiIntFormula := BiIntFormula.dnIter m ((BiIntFormula.var q).imp εx)
    have h := (hasAlgSemantics_subst_entails hsem hmem φ₂ x q).1
    have hex₁ : εx.subst (Function.update Term.var q εx) = εx :=
      subst_oneVar_update_fresh hxq
    have hex₂ : εx.subst (Function.update Term.var q δx) = εx :=
      subst_oneVar_update_fresh hxq
    have hsub₁ : φ₂.subst (Function.update Term.var q εx) = BiIntFormula.dnIter m (εx.imp εx) := by
      simp only [φ₂, BiIntFormula.subst_dnIter, BiIntFormula.subst_imp, BiIntFormula.subst_var,
        Function.update_self, hex₁]
    have hsub₂ : φ₂.subst (Function.update Term.var q δx) = BiIntFormula.dnIter m (δx.imp εx) := by
      simp only [φ₂, BiIntFormula.subst_dnIter, BiIntFormula.subst_imp, BiIntFormula.subst_var,
        Function.update_self, hex₂]
    change wBIL.entails {Term.var x, φ₂.subst (Function.update Term.var q εx)}
      (φ₂.subst (Function.update Term.var q δx)) at h
    rw [hsub₁, hsub₂] at h
    exact h

end Prop33

/-! ### 4. Bi-Heyting Equations vs. `wBIL`-Interderivability -/

section EquationalVsWeak

private lemma eqConseq_biHeytingClass_imp_top_of_eq (φ ψ : BiIntFormula)
    (h : EqConseq biHeytingClass.{w} ∅ (φ, ψ)) :
    EqConseq biHeytingClass.{w} ∅ (φ.imp ψ, BiIntFormula.top) := by
  intro A hA v hv
  rcases mem_biHeytingClass_iff.mp hA with ⟨inst, hstr⟩
  let _ : BiheytingAlgebra A := inst
  have hreal : ∀ t : BiIntFormula,
      @Term.realize biIntLang A A.str ℕ v t =
        @Term.realize biIntLang A (biIntStructureOfBiheyting A) ℕ v t := fun t ↦ by
    rw [← hstr]
  have heq := h A hA v (fun _ hmem ↦ False.elim hmem)
  dsimp only at heq ⊢
  rw [hreal φ, hreal ψ] at heq
  rw [hreal (φ.imp ψ), hreal BiIntFormula.top, BiIntFormula.realize_imp, BiIntFormula.realize_top]
  rw [heq, himp_self]

/-- An equation `φ = ψ` holds across `biHeytingClass.{w}` iff `φ` and `ψ` are mutually
derivable in `wBIHPrv`. -/
theorem biHeytingClass_eq_iff_wBIHPrv_interderivable (φ ψ : BiIntFormula) :
    EqConseq biHeytingClass.{w} ∅ (φ, ψ) ↔ wBIHPrv {φ} ψ ∧ wBIHPrv {ψ} φ := by
  constructor
  · intro heq
    have hs₁ : sBIHPrv ∅ (φ.imp ψ) := sBIHPrv.complete_biHeytingClass.{w} (by
      simpa only [Set.image_empty] using eqConseq_biHeytingClass_imp_top_of_eq φ ψ heq)
    have hs₂ : sBIHPrv ∅ (ψ.imp φ) := sBIHPrv.complete_biHeytingClass.{w} (by
      simpa only [Set.image_empty] using eqConseq_biHeytingClass_imp_top_of_eq ψ φ heq.symm_eq)
    have hw₁ : wBIHPrv ∅ (φ.imp ψ) := wBIHPrv_empty_iff_sBIHPrv_empty.mpr hs₁
    have hw₂ : wBIHPrv ∅ (ψ.imp φ) := wBIHPrv_empty_iff_sBIHPrv_empty.mpr hs₂
    have hins₁ : insert φ (∅ : Set BiIntFormula) = {φ} := by ext; simp
    have hins₂ : insert ψ (∅ : Set BiIntFormula) = {ψ} := by ext; simp
    exact ⟨hins₁ ▸ wBIHPrv.deduction_iff.mpr hw₁, hins₂ ▸ wBIHPrv.deduction_iff.mpr hw₂⟩
  · rintro ⟨h₁, h₂⟩
    have hins₁ : ({φ} : Set BiIntFormula) = insert φ ∅ := by ext; simp
    have hins₂ : ({ψ} : Set BiIntFormula) = insert ψ ∅ := by ext; simp
    rw [hins₁] at h₁
    rw [hins₂] at h₂
    have hs₁ : sBIHPrv ∅ (φ.imp ψ) :=
      wBIHPrv_empty_iff_sBIHPrv_empty.mp (wBIHPrv.deduction_iff.mp h₁)
    have hs₂ : sBIHPrv ∅ (ψ.imp φ) :=
      wBIHPrv_empty_iff_sBIHPrv_empty.mp (wBIHPrv.deduction_iff.mp h₂)
    have heq₁ := sBIHPrv.eqConseq_biHeytingClass.{w} hs₁
    have heq₂ := sBIHPrv.eqConseq_biHeytingClass.{w} hs₂
    simp only [Set.image_empty] at heq₁ heq₂
    intro A hA v hv
    rcases mem_biHeytingClass_iff.mp hA with ⟨inst, hstr⟩
    let _ : BiheytingAlgebra A := inst
    have hreal : ∀ t : BiIntFormula,
        @Term.realize biIntLang A A.str ℕ v t =
          @Term.realize biIntLang A (biIntStructureOfBiheyting A) ℕ v t := fun t ↦ by
      rw [← hstr]
    have h1 := heq₁ A hA v hv
    have h2 := heq₂ A hA v hv
    dsimp only at h1 h2 ⊢
    rw [hreal (φ.imp ψ), hreal BiIntFormula.top, BiIntFormula.realize_imp,
      BiIntFormula.realize_top] at h1
    rw [hreal (ψ.imp φ), hreal BiIntFormula.top, BiIntFormula.realize_imp,
      BiIntFormula.realize_top] at h2
    rw [hreal φ, hreal ψ]
    exact le_antisymm (himp_eq_top_iff.mp h1) (himp_eq_top_iff.mp h2)

/-- Equivalent `SententialLogic` formulation of `biHeytingClass_eq_iff_wBIHPrv_interderivable`:
`EqConseq biHeytingClass.{w} ∅ (φ, ψ) ↔ wBIL.Interderivable {φ} {ψ}`. -/
theorem biHeytingClass_eq_iff_wBIL_interderivable (φ ψ : BiIntFormula) :
    EqConseq biHeytingClass.{w} ∅ (φ, ψ) ↔ wBIL.Interderivable {φ} {ψ} := by
  rw [biHeytingClass_eq_iff_wBIHPrv_interderivable, SententialLogic.interderivable_iff,
    SententialLogic.entailsSet_singleton_right, SententialLogic.entailsSet_singleton_right,
    wBIL_entails_iff, wBIL_entails_iff]

end EquationalVsWeak

/-! ### 5. Non-Existence of Algebraic Semantics for `wBIL` over `biHeytingClass` -/

section NoAlgSemanticsTheorem

/-- One-step zig-zag reachability from `center` to `(w₀, 2n)` in `xmasLightsM M w₀ n`. -/
theorem xmasLightsM_zigzag_center (M : KripkeModel.{w}) (w₀ : M.World) (n : ℕ) :
    (xmasLightsM M w₀ n).zigzag .center
      (XmasWorld.copy ⟨2 * n, Nat.lt_succ_self (2 * n)⟩ w₀) :=
  ⟨.center, le_rfl, (xmasLightsM_le_iff M w₀ n).mpr (xmasLe_to_center M w₀ n)⟩

private lemma xmasLightsM_zigzag_step_even (M : KripkeModel.{w}) (w₀ : M.World) (n k : ℕ)
    (hk : k + 1 ≤ n) :
    (xmasLightsM M w₀ n).zigzag
      (XmasWorld.copy ⟨2 * (k + 1), by omega⟩ w₀)
      (XmasWorld.copy ⟨2 * k, by omega⟩ w₀) := by
  refine ⟨XmasWorld.copy ⟨2 * k + 1, by omega⟩ w₀, ?_, ?_⟩
  · refine (xmasLightsM_le_iff M w₀ n).mpr
      (xmasLe_zig M w₀ n ⟨2 * (k + 1), by omega⟩ ⟨2 * k + 1, by omega⟩
        ⟨k + 1, Nat.two_mul (k + 1)⟩ ?_)
    right
    dsimp only
    omega
  · exact (xmasLightsM_le_iff M w₀ n).mpr
      (xmasLe_zig M w₀ n ⟨2 * k, by omega⟩ ⟨2 * k + 1, by omega⟩ ⟨k, Nat.two_mul k⟩ (Or.inl rfl))

/-- `k`-step zig-zag reachability from `(w₀, 2k)` to `(w₀, 0)` in `xmasLightsM M w₀ n` for
all `k ≤ n`. -/
theorem xmasLightsM_zigzagIter_even (M : KripkeModel.{w}) (w₀ : M.World) (n k : ℕ)
    (hk : k ≤ n) :
    (xmasLightsM M w₀ n).zigzagIter k
      (XmasWorld.copy ⟨2 * k, by omega⟩ w₀)
      (XmasWorld.copy ⟨0, Nat.succ_pos _⟩ w₀) := by
  induction k with
  | zero => exact KripkeModel.zigzagIter.refl _ 0 _
  | succ k ih =>
    let u₁ : (xmasLightsM M w₀ n).World := XmasWorld.copy ⟨2 * (k + 1), by omega⟩ w₀
    let u₀ : (xmasLightsM M w₀ n).World := XmasWorld.copy ⟨0, Nat.succ_pos _⟩ w₀
    change (xmasLightsM M w₀ n).zigzagIter (k + 1) u₁ u₀
    rw [KripkeModel.zigzagIter_succ]
    exact ⟨XmasWorld.copy ⟨2 * k, by omega⟩ w₀,
      xmasLightsM_zigzag_step_even M w₀ n k hk,
      ih (Nat.le_of_succ_le hk)⟩

/-- `(n + 1)`-step zig-zag reachability from `center` to `(w₀, 0)` in `xmasLightsM M w₀ n`. -/
theorem xmasLightsM_zigzagIter_center (M : KripkeModel.{w}) (w₀ : M.World) (n : ℕ) :
    (xmasLightsM M w₀ n).zigzagIter (n + 1) .center
      (XmasWorld.copy ⟨0, Nat.succ_pos _⟩ w₀) :=
  ⟨XmasWorld.copy ⟨2 * n, Nat.lt_succ_self (2 * n)⟩ w₀,
    xmasLightsM_zigzag_center M w₀ n,
    xmasLightsM_zigzagIter_even M w₀ n n le_rfl⟩

/-- Any `τ`-algebraic semantics for `wBIL` over `biHeytingClass` must contain an equation
`e ∈ τ` whose `var 0`-substitution is not valid in `biHeytingClass` (otherwise `wBIL` would be
inconsistent). -/
theorem exists_invalid_tau_of_hasAlgSemantics_wBIL
    {τ : Set (biIntLang.Term (Fin 1) × biIntLang.Term (Fin 1))}
    (hsem : HasAlgSemantics wBIL biHeytingClass.{w} τ) :
    ∃ e ∈ τ, ¬ EqConseq biHeytingClass.{w} ∅ (substEq1 e (.var 0)) := by
  by_contra hno
  push Not at hno
  have hconseq : EqConseqSet biHeytingClass.{w} (applyEqTransSet τ ∅)
      (applyEqTrans τ (.var 0)) := by
    rintro p ⟨e, he, rfl⟩
    exact (hno e he).mono (Set.empty_subset _)
  have hvar : wBIHPrv ∅ (BiIntFormula.var 0) :=
    (wBIL_entails_iff ∅ (BiIntFormula.var 0)).mp ((hsem ∅ (BiIntFormula.var 0)).mpr hconseq)
  have hbot : wBIHPrv ∅ BiIntFormula.bot := by
    simpa only [Set.image_empty, BiIntFormula.subst_var] using
      hvar.subst (fun _ ↦ BiIntFormula.bot)
  let M₀ : KripkeModel.{0} := KripkeModel.mkOfMono (World := Unit) (fun _ ↦ ∅)
    (fun _ _ _ _ h ↦ h)
  have hforces : M₀.forces () BiIntFormula.bot :=
    hbot.locConseq M₀ () fun _ hmem ↦ False.elim hmem
  exact KripkeModel.forces_bot M₀ () hforces

private lemma not_hasAlgSemantics_of_non_wBIHPrv {K : Set (Bundled.{w} biIntLang.Structure)}
    {τ : Set (biIntLang.Term (Fin 1) × biIntLang.Term (Fin 1))}
    (hsem : HasAlgSemantics wBIL K τ) {ε δ : biIntLang.Term (Fin 1)}
    (hmem : (ε, δ) ∈ τ ∨ (δ, ε) ∈ τ)
    (hnprv : ¬ wBIHPrv {ε.subst (fun _ ↦ BiIntFormula.var 0)}
      (δ.subst (fun _ ↦ BiIntFormula.var 0))) : False := by
  let α : BiIntFormula := ε.subst (fun _ ↦ BiIntFormula.var 0)
  let β : BiIntFormula := δ.subst (fun _ ↦ BiIntFormula.var 0)
  change ¬ wBIHPrv {α} β at hnprv
  rw [wBIHPrv_iff_locConseq.{0}, locConseq_iff] at hnprv
  push Not at hnprv
  rcases hnprv with ⟨M, w₀, hMα, hMnβ⟩
  have hα : M.forces w₀ α := hMα α (Set.mem_singleton α)
  let n : ℕ := max α.biDepth β.biDepth
  let M' : KripkeModel.{0} := xmasLightsM M w₀ n
  let wCopy : M'.World := XmasWorld.copy ⟨0, Nat.succ_pos _⟩ w₀
  let wCenter : M'.World := XmasWorld.center
  have hbisim : M.NBisim M' (2 * n) w₀ wCopy := xmasLightsM_nbisim M w₀ n
  have hα_depth : α.biDepth ≤ 2 * n := (le_max_left α.biDepth β.biDepth).trans (by omega)
  have hβ_depth : β.biDepth ≤ 2 * n := (le_max_right α.biDepth β.biDepth).trans (by omega)
  have hα' : M'.forces wCopy α := (hbisim.forces_iff hα_depth).mp hα
  have hnβ' : ¬ M'.forces wCopy β := fun hβ ↦ hMnβ ((hbisim.forces_iff hβ_depth).mpr hβ)
  have hnimp : ¬ M'.forces wCopy (α.imp β) := fun himp ↦
    hnβ' ((KripkeModel.forces_imp M' wCopy α β).mp himp wCopy le_rfl hα')
  have hncenter : ¬ M'.forces wCenter (BiIntFormula.dnIter (n + 1) (α.imp β)) := by
    rw [KripkeModel.forces_dnIter_iff]
    intro h
    exact hnimp (h wCopy (xmasLightsM_zigzagIter_center M w₀ n))
  have hββ : wBIHPrv ∅ (BiIntFormula.dnIter (n + 1) (β.imp β)) :=
    wBIHPrv.dnIter_of_empty (n + 1) ∅ (wBIHPrv.imp_refl ∅ β)
  have hcenter_ββ : M'.forces wCenter (BiIntFormula.dnIter (n + 1) (β.imp β)) :=
    hββ.locConseq M' wCenter fun _ hmem ↦ False.elim hmem
  have hcenter_var : M'.forces wCenter (BiIntFormula.var 0) := by
    rw [KripkeModel.forces_var, mem_xmasLightsM_val]
    exact (xmasValPred_center M n 0).mpr trivial
  have hprv : wBIHPrv {BiIntFormula.var 0, BiIntFormula.dnIter (n + 1) (β.imp β)}
      (BiIntFormula.dnIter (n + 1) (α.imp β)) := by
    rw [← wBIL_entails_iff]
    rcases hmem with h12 | h21
    · exact (hasAlgSemantics_wBIL_dnIter_imp hsem h12 (n + 1) 0).1
    · exact (hasAlgSemantics_wBIL_dnIter_imp hsem h21 (n + 1) 0).2
  have hforce := hprv.locConseq M' wCenter fun γ hγ ↦ by
    rcases Set.mem_insert_iff.mp hγ with rfl | hγ'
    · exact hcenter_var
    · rw [Set.mem_singleton_iff.mp hγ']
      exact hcenter_ββ
  exact hncenter hforce

/-- **Main impossibility theorem**: there is no `τ(x)`-algebraic semantics for `wBIL` with
respect to `biHeytingClass.{w}`. -/
theorem not_hasAlgSemantics_wBIL_biHeytingClass
    (τ : Set (biIntLang.Term (Fin 1) × biIntLang.Term (Fin 1))) :
    ¬ HasAlgSemantics wBIL biHeytingClass.{w} τ := by
  intro hsem
  obtain ⟨⟨ε, δ⟩, hmem, hinvalid⟩ := exists_invalid_tau_of_hasAlgSemantics_wBIL hsem
  have hnot : ¬ (wBIHPrv {ε.subst (fun _ ↦ BiIntFormula.var 0)}
        (δ.subst (fun _ ↦ BiIntFormula.var 0)) ∧
      wBIHPrv {δ.subst (fun _ ↦ BiIntFormula.var 0)}
        (ε.subst (fun _ ↦ BiIntFormula.var 0))) := by
    rwa [← biHeytingClass_eq_iff_wBIHPrv_interderivable.{w}]
  rcases not_and_or.mp hnot with h1 | h2
  · exact not_hasAlgSemantics_of_non_wBIHPrv hsem (Or.inl hmem) h1
  · exact not_hasAlgSemantics_of_non_wBIHPrv hsem (Or.inr hmem) h2

end NoAlgSemanticsTheorem

end Papers.arxiv_2503_17159
