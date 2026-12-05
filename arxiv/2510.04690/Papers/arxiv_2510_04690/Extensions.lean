module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Berg, Ryszard Szwarc,
   "Indeterminate Jacobi operators II", arXiv:2510.04690, https://arxiv.org/abs/2510.04690v2, DOI:
   https://doi.org/10.1007/s43036-026-00537-2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_04690.DomainCriterion
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint

import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint

/-!
# Parametrization of Self-Adjoint Extensions $T_t$

This module formalizes the von Neumann / Kreĭn parametrization of all self-adjoint extensions $T_t$
($t \in \mathbb{R} \cup \{\infty\}$, encoded via `Option ℝ`) of the indeterminate closed Jacobi
operator $T = \overline{(J, \mathcal{F})}$ from Section 2 of `arXiv:2510.04690`
(`besz10.tex:281-287`):

1. Boundary seed vectors `extSeed a b ha hind t` ($\mathfrak{q}_0 + r \mathfrak{p}_0$ for
   `t = some r` and $\mathfrak{p}_0$ for `t = none`), direct-sum domain decomposition
   `extDomain` (`eq:domTt`), and `sympForm` characterization of `extDomain` inside $D(T^*)$.
2. Self-adjoint extensions `saExt a b ha hind t` ($T_t := T^*|_{D(T_t)}$), proof that every $T_t$
   is self-adjoint, complete classification `eq_saExt_of_le_of_isSelfAdjoint` of all self-adjoint
   extensions of $T$, and injectivity `saExt_injective`.
3. Nonreal nonvanishing of the characteristic denominators $B(z) + r D(z)$ and $D(z)$.

## Main declarations

* `Papers.arxiv_2510_04690.extSeed`, `Papers.arxiv_2510_04690.extDomain`,
  `Papers.arxiv_2510_04690.saExt`: self-adjoint extensions $T_t$ (`eq:domTt`).
* `Papers.arxiv_2510_04690.disjoint_jacobiClosure_span_extSeed`: direct-sum decomposition.
* `Papers.arxiv_2510_04690.isSelfAdjoint_saExt`: self-adjointness of every $T_t$.
* `Papers.arxiv_2510_04690.eq_saExt_of_le_of_isSelfAdjoint`,
  `Papers.arxiv_2510_04690.saExt_injective`: full bijective parametrization of all self-adjoint
  extensions of $T$.
* `Papers.arxiv_2510_04690.nevB1_add_mul_nevD1_ne_zero_of_im_ne_zero`,
  `Papers.arxiv_2510_04690.nevD1_ne_zero_of_im_ne_zero`: nonvanishing off $\mathbb{R}$.

## Source correspondence

Corresponds to `besz10.tex` (`arXiv:2510.04690`):
* Section 2 (`besz10.tex:281-287`): `eq:domTt`, self-adjointness, and full classification.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_04690

open MeasureTheory Polynomial JacobiOperator Filter
open scoped ENNReal InnerProductSpace LinearPMap Topology

local notation "ℓ²" => lp (fun _ : ℕ ↦ ℂ) 2

/-! ### Boundary Seed Vectors and Direct-Sum Domain `eq:domTt` -/

/-- The one-dimensional boundary seed vector spanning $D(T_t) / D(T)$:
$\mathfrak{q}_0 + r \mathfrak{p}_0$ for `t = some r` and $\mathfrak{p}_0$ for `t = none` ($\infty$).
-/
def extSeed (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) : Option ℝ → ℓ²
  | some r => vecQ a b ha hind 0 + (r : ℂ) • vecP a b ha hind 0
  | none => vecP a b ha hind 0

lemma extSeed_some (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (r : ℝ) :
    extSeed a b ha hind (some r) = vecQ a b ha hind 0 + (r : ℂ) • vecP a b ha hind 0 := by rfl

lemma extSeed_none (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) :
    extSeed a b ha hind none = vecP a b ha hind 0 := by rfl

theorem extSeed_mem_adjoint_domain (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (t : Option ℝ) : extSeed a b ha hind t ∈ (jacobiClosure a b)†.domain := by
  cases t with
  | none => exact vecP_mem_adjoint_domain ha hind 0
  | some r =>
    exact (jacobiClosure a b)†.domain.add_mem (vecQ_mem_adjoint_domain ha hind 0)
      ((jacobiClosure a b)†.domain.smul_mem (r : ℂ) (vecP_mem_adjoint_domain ha hind 0))

theorem extSeed_notMem_jacobiClosure_domain (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (t : Option ℝ) :
    extSeed a b ha hind t ∉ (jacobiClosure a b).domain := by
  cases t with
  | none => exact vecP_notMem_jacobiClosure_domain ha hind 0
  | some r =>
    intro hmem
    have hp := (mem_jacobiClosure_domain_iff_sympForm ha hind
      (extSeed_mem_adjoint_domain a b ha hind (some r))).mp hmem |>.2
    have hmk : (⟨extSeed a b ha hind (some r),
          extSeed_mem_adjoint_domain a b ha hind (some r)⟩ : (jacobiClosure a b)†.domain) =
        ⟨vecQ a b ha hind 0, vecQ_mem_adjoint_domain ha hind 0⟩ +
          (r : ℂ) • ⟨vecP a b ha hind 0, vecP_mem_adjoint_domain ha hind 0⟩ := rfl
    rw [hmk, sympForm_add_right, sympForm_smul_right, sympForm_vecP_zero_vecQ,
      sympForm_vecP_zero_vecP, nevB_self, nevD_self, mul_zero, add_zero] at hp
    exact neg_ne_zero.mpr one_ne_zero hp

lemma sympForm_extSeed_eq (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (t : Option ℝ) (y : (jacobiClosure a b)†.domain) :
    sympForm a b ⟨extSeed a b ha hind t, extSeed_mem_adjoint_domain a b ha hind t⟩ y =
      match t with
      | some r =>
          sympForm a b ⟨vecQ a b ha hind 0, vecQ_mem_adjoint_domain ha hind 0⟩ y +
            (r : ℂ) * sympForm a b ⟨vecP a b ha hind 0, vecP_mem_adjoint_domain ha hind 0⟩ y
      | none =>
          sympForm a b ⟨vecP a b ha hind 0, vecP_mem_adjoint_domain ha hind 0⟩ y := by
  cases t with
  | none => rfl
  | some r =>
    have hmk : (⟨extSeed a b ha hind (some r),
          extSeed_mem_adjoint_domain a b ha hind (some r)⟩ : (jacobiClosure a b)†.domain) =
        ⟨vecQ a b ha hind 0, vecQ_mem_adjoint_domain ha hind 0⟩ +
          (r : ℂ) • ⟨vecP a b ha hind 0, vecP_mem_adjoint_domain ha hind 0⟩ := rfl
    rw [hmk, sympForm_add_left, sympForm_smul_left, RCLike.star_def, Complex.conj_ofReal]

lemma sympForm_extSeed_self (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (t : Option ℝ) (ht : extSeed a b ha hind t ∈ (jacobiClosure a b)†.domain :=
      extSeed_mem_adjoint_domain a b ha hind t) :
    sympForm a b ⟨extSeed a b ha hind t, ht⟩ ⟨extSeed a b ha hind t, ht⟩ = 0 := by
  have hcanon :
      sympForm a b ⟨extSeed a b ha hind t, ht⟩ ⟨extSeed a b ha hind t, ht⟩ =
        sympForm a b
          ⟨extSeed a b ha hind t, extSeed_mem_adjoint_domain a b ha hind t⟩
          ⟨extSeed a b ha hind t, extSeed_mem_adjoint_domain a b ha hind t⟩ :=
    congrArg₂ (sympForm a b) (Subtype.ext rfl) (Subtype.ext rfl)
  rw [hcanon]
  cases t with
  | none =>
    have hmk : (⟨extSeed a b ha hind none,
          extSeed_mem_adjoint_domain a b ha hind none⟩ : (jacobiClosure a b)†.domain) =
        ⟨vecP a b ha hind 0, vecP_mem_adjoint_domain ha hind 0⟩ := rfl
    rw [hmk, sympForm_vecP_zero_vecP, nevD_self]
  | some r =>
    rw [sympForm_extSeed_eq]
    have hmk : (⟨extSeed a b ha hind (some r),
          extSeed_mem_adjoint_domain a b ha hind (some r)⟩ : (jacobiClosure a b)†.domain) =
        ⟨vecQ a b ha hind 0, vecQ_mem_adjoint_domain ha hind 0⟩ +
          (r : ℂ) • ⟨vecP a b ha hind 0, vecP_mem_adjoint_domain ha hind 0⟩ := rfl
    rw [hmk, sympForm_add_right, sympForm_add_right, sympForm_smul_right, sympForm_smul_right,
      sympForm_vecQ_zero_vecQ, sympForm_vecQ_zero_vecP, sympForm_vecP_zero_vecQ,
      sympForm_vecP_zero_vecP, nevA_self, nevC_self, nevB_self, nevD_self]
    ring

/-- The domain $D(T_t) = D(T) \oplus \mathbb{C} \cdot \mathrm{seed}(t)$ (`eq:domTt`). -/
def extDomain (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (t : Option ℝ) :
    Submodule ℂ ℓ² :=
  (jacobiClosure a b).domain ⊔ Submodule.span ℂ {extSeed a b ha hind t}

lemma extDomain_def (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (t : Option ℝ) :
    extDomain a b ha hind t =
      (jacobiClosure a b).domain ⊔ Submodule.span ℂ {extSeed a b ha hind t} := by rfl

theorem disjoint_jacobiClosure_span_extSeed (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (t : Option ℝ) :
    Disjoint (jacobiClosure a b).domain (Submodule.span ℂ {extSeed a b ha hind t}) := by
  rw [disjoint_iff, Submodule.eq_bot_iff]
  intro x hx
  rcases Submodule.mem_inf.mp hx with ⟨hxT, hxs⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hxs
  by_cases hc0 : c = 0
  · rw [← hc, hc0, zero_smul]
  · exfalso
    apply extSeed_notMem_jacobiClosure_domain a b ha hind t
    have hsmul : c⁻¹ • x ∈ (jacobiClosure a b).domain := (jacobiClosure a b).domain.smul_mem _ hxT
    simpa only [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul] using hsmul

theorem extDomain_le_adjoint_domain (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (t : Option ℝ) :
    extDomain a b ha hind t ≤ (jacobiClosure a b)†.domain :=
  sup_le ((jacobiClosure_isFormalAdjoint a b).le_adjoint (dense_jacobiClosure_domain a b)).1
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (extSeed_mem_adjoint_domain a b ha hind t)))

/-! ### Self-Adjoint Extensions $T_t$, Self-Adjointness, and Full Classification -/

/-- The self-adjoint extension $T_t$ ($t \in \mathbb{R} \cup \{\infty\}$), obtained as the
restriction of $T^*$ to $D(T_t)$ (`eq:domTt`, `besz10.tex:283-287`). -/
def saExt (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (t : Option ℝ) :
    ℓ² →ₗ.[ℂ] ℓ² where
  domain := extDomain a b ha hind t
  toFun :=
    { toFun := fun x ↦ (jacobiClosure a b)† ⟨x.1, extDomain_le_adjoint_domain a b ha hind t x.2⟩
      map_add' := fun x y ↦ by
        change (jacobiClosure a b)†
          (⟨x.1, extDomain_le_adjoint_domain a b ha hind t x.2⟩ +
            ⟨y.1, extDomain_le_adjoint_domain a b ha hind t y.2⟩) = _
        rw [LinearPMap.map_add]
      map_smul' := fun c x ↦ by
        change (jacobiClosure a b)†
          (c • ⟨x.1, extDomain_le_adjoint_domain a b ha hind t x.2⟩) = _
        rw [LinearPMap.map_smul, RingHom.id_apply] }

@[simp]
lemma saExt_domain (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (t : Option ℝ) :
    (saExt a b ha hind t).domain = extDomain a b ha hind t := by rfl

lemma saExt_apply (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (t : Option ℝ)
    (x : (saExt a b ha hind t).domain)
    (hx : (x : ℓ²) ∈ (jacobiClosure a b)†.domain :=
      extDomain_le_adjoint_domain a b ha hind t (saExt_domain a b ha hind t ▸ x.2)) :
    saExt a b ha hind t x = (jacobiClosure a b)† ⟨(x : ℓ²), hx⟩ :=
  congrArg (jacobiClosure a b)† (Subtype.ext rfl)

lemma jacobiClosure_le_saExt (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (t : Option ℝ) : jacobiClosure a b ≤ saExt a b ha hind t := by
  refine ⟨fun _ hx ↦ Submodule.mem_sup_left hx, fun x y hxy ↦ ?_⟩
  rw [saExt_apply a b ha hind t y]
  have hle := (jacobiClosure_isFormalAdjoint a b).le_adjoint (dense_jacobiClosure_domain a b)
  exact hle.2 (y := ⟨(y : ℓ²), _⟩) hxy

lemma saExt_le_adjoint (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (t : Option ℝ) : saExt a b ha hind t ≤ (jacobiClosure a b)† :=
  ⟨extDomain_le_adjoint_domain a b ha hind t, fun x y hxy ↦ by
    rw [saExt_apply a b ha hind t x]; exact congrArg (jacobiClosure a b)† (Subtype.ext hxy)⟩

lemma dense_saExt_domain (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (t : Option ℝ) : Dense ((saExt a b ha hind t).domain : Set ℓ²) :=
  (dense_jacobiClosure_domain a b).mono (jacobiClosure_le_saExt a b ha hind t).1

private lemma sympForm_eq_zero_of_mem_extDomain (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (t : Option ℝ)
    {x y : ℓ²} (hx : x ∈ extDomain a b ha hind t) (hy : y ∈ extDomain a b ha hind t) :
    sympForm a b ⟨x, extDomain_le_adjoint_domain a b ha hind t hx⟩
      ⟨y, extDomain_le_adjoint_domain a b ha hind t hy⟩ = 0 := by
  obtain ⟨x₀, hx₀, xs, hxs, hxe⟩ := Submodule.mem_sup.mp hx
  obtain ⟨y₀, hy₀, ys, hys, hye⟩ := Submodule.mem_sup.mp hy
  obtain ⟨cx, rfl⟩ := Submodule.mem_span_singleton.mp hxs
  obtain ⟨cy, rfl⟩ := Submodule.mem_span_singleton.mp hys
  have hx₀' :=
    ((jacobiClosure_isFormalAdjoint a b).le_adjoint (dense_jacobiClosure_domain a b)).1 hx₀
  have hy₀' :=
    ((jacobiClosure_isFormalAdjoint a b).le_adjoint (dense_jacobiClosure_domain a b)).1 hy₀
  have hs := extSeed_mem_adjoint_domain a b ha hind t
  have hmx : (⟨x, extDomain_le_adjoint_domain a b ha hind t hx⟩ : (jacobiClosure a b)†.domain) =
      ⟨x₀, hx₀'⟩ + cx • ⟨extSeed a b ha hind t, hs⟩ := Subtype.ext hxe.symm
  have hmy : (⟨y, extDomain_le_adjoint_domain a b ha hind t hy⟩ : (jacobiClosure a b)†.domain) =
      ⟨y₀, hy₀'⟩ + cy • ⟨extSeed a b ha hind t, hs⟩ := Subtype.ext hye.symm
  have h00 : sympForm a b ⟨x₀, hx₀'⟩ ⟨y₀, hy₀'⟩ = 0 := by
    have h := sympForm_eq_zero_of_mem_domain a b hy₀ ⟨x₀, hx₀'⟩
    simpa only [Subtype.mk.injEq] using h
  have h0s : sympForm a b ⟨x₀, hx₀'⟩ ⟨extSeed a b ha hind t, hs⟩ = 0 := by
    rw [sympForm_conj_symm]
    have h := sympForm_eq_zero_of_mem_domain a b hx₀ ⟨extSeed a b ha hind t, hs⟩
    have h' : sympForm a b ⟨extSeed a b ha hind t, hs⟩ ⟨x₀, hx₀'⟩ = 0 := by
      simpa only [Subtype.mk.injEq] using h
    rw [h', star_zero, neg_zero]
  have hs0 : sympForm a b ⟨extSeed a b ha hind t, hs⟩ ⟨y₀, hy₀'⟩ = 0 := by
    have h := sympForm_eq_zero_of_mem_domain a b hy₀ ⟨extSeed a b ha hind t, hs⟩
    simpa only [Subtype.mk.injEq] using h
  have hss : sympForm a b ⟨extSeed a b ha hind t, hs⟩ ⟨extSeed a b ha hind t, hs⟩ = 0 :=
    sympForm_extSeed_self a b ha hind t hs
  rw [hmx, hmy, sympForm_add_left, sympForm_add_right, sympForm_add_right,
    sympForm_smul_right, sympForm_smul_left, sympForm_smul_left, sympForm_smul_right,
    h00, h0s, hs0, hss]
  ring

theorem isFormalAdjoint_saExt (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (t : Option ℝ) : (saExt a b ha hind t).IsFormalAdjoint (saExt a b ha hind t) := by
  intro x y
  have hω := sympForm_eq_zero_of_mem_extDomain a b ha hind t x.2 y.2
  rw [sympForm_def] at hω
  exact sub_eq_zero.mp hω

theorem mem_extDomain_iff_sympForm_extSeed (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (t : Option ℝ) {y : ℓ²}
    (hy : y ∈ (jacobiClosure a b)†.domain) :
    y ∈ extDomain a b ha hind t ↔
      sympForm a b ⟨extSeed a b ha hind t, extSeed_mem_adjoint_domain a b ha hind t⟩
        ⟨y, hy⟩ = 0 := by
  constructor
  · intro hy_ext
    have h := sympForm_eq_zero_of_mem_extDomain a b ha hind t
      (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))) hy_ext
    exact (congrArg₂ (sympForm a b) (Subtype.ext rfl) (Subtype.ext rfl)).trans h
  · intro hω
    cases t with
    | none =>
      let α : ℂ := sympForm a b ⟨vecQ a b ha hind 0, vecQ_mem_adjoint_domain ha hind 0⟩ ⟨y, hy⟩
      let w : ℓ² := y - α • vecP a b ha hind 0
      have hw_adj : w ∈ (jacobiClosure a b)†.domain :=
        (jacobiClosure a b)†.domain.sub_mem hy
          ((jacobiClosure a b)†.domain.smul_mem α (vecP_mem_adjoint_domain ha hind 0))
      have hw_mk : (⟨w, hw_adj⟩ : (jacobiClosure a b)†.domain) =
          ⟨y, hy⟩ + (-α) • ⟨vecP a b ha hind 0, vecP_mem_adjoint_domain ha hind 0⟩ := by
        ext n; simp [w, sub_eq_add_neg]
      have hq : sympForm a b ⟨vecQ a b ha hind 0, vecQ_mem_adjoint_domain ha hind 0⟩
          ⟨w, hw_adj⟩ = 0 := by
        rw [hw_mk, sympForm_add_right, sympForm_smul_right, sympForm_vecQ_zero_vecP,
          nevC_self, mul_one]
        dsimp only [α]
        ring
      have hp : sympForm a b ⟨vecP a b ha hind 0, vecP_mem_adjoint_domain ha hind 0⟩
          ⟨w, hw_adj⟩ = 0 := by
        rw [hw_mk, sympForm_add_right, sympForm_smul_right, sympForm_vecP_zero_vecP,
          nevD_self, mul_zero, add_zero]
        exact hω
      have hw_dom : w ∈ (jacobiClosure a b).domain :=
        (mem_jacobiClosure_domain_iff_sympForm ha hind hw_adj).mpr ⟨hq, hp⟩
      have hy_eq : y = w + α • extSeed a b ha hind none := by
        simp [w, extSeed_none]
      rw [hy_eq]
      exact Submodule.add_mem_sup hw_dom
        (Submodule.smul_mem _ α (Submodule.subset_span (Set.mem_singleton _)))
    | some r =>
      let α : ℂ := -sympForm a b ⟨vecP a b ha hind 0, vecP_mem_adjoint_domain ha hind 0⟩ ⟨y, hy⟩
      let w : ℓ² := y - α • extSeed a b ha hind (some r)
      have hw_adj : w ∈ (jacobiClosure a b)†.domain :=
        (jacobiClosure a b)†.domain.sub_mem hy
          ((jacobiClosure a b)†.domain.smul_mem α (extSeed_mem_adjoint_domain a b ha hind (some r)))
      have hw_mk : (⟨w, hw_adj⟩ : (jacobiClosure a b)†.domain) =
          ⟨y, hy⟩ + (-α) •
            ⟨extSeed a b ha hind (some r), extSeed_mem_adjoint_domain a b ha hind (some r)⟩ := by
        ext n; simp [w, sub_eq_add_neg]
      have hs_mk : (⟨extSeed a b ha hind (some r),
            extSeed_mem_adjoint_domain a b ha hind (some r)⟩ : (jacobiClosure a b)†.domain) =
          ⟨vecQ a b ha hind 0, vecQ_mem_adjoint_domain ha hind 0⟩ +
            (r : ℂ) • ⟨vecP a b ha hind 0, vecP_mem_adjoint_domain ha hind 0⟩ := rfl
      have hp : sympForm a b ⟨vecP a b ha hind 0, vecP_mem_adjoint_domain ha hind 0⟩
          ⟨w, hw_adj⟩ = 0 := by
        rw [hw_mk, sympForm_add_right, sympForm_smul_right, hs_mk, sympForm_add_right,
          sympForm_smul_right, sympForm_vecP_zero_vecQ, sympForm_vecP_zero_vecP,
          nevB_self, nevD_self]
        dsimp only [α]
        ring
      have hseed : sympForm a b
          ⟨extSeed a b ha hind (some r), extSeed_mem_adjoint_domain a b ha hind (some r)⟩
          ⟨w, hw_adj⟩ = 0 := by
        rw [hw_mk, sympForm_add_right, sympForm_smul_right, sympForm_extSeed_self, mul_zero,
          add_zero]
        exact hω
      rw [sympForm_extSeed_eq] at hseed
      have hq : sympForm a b ⟨vecQ a b ha hind 0, vecQ_mem_adjoint_domain ha hind 0⟩
          ⟨w, hw_adj⟩ = 0 := by
        linear_combination hseed - (r : ℂ) * hp
      have hw_dom : w ∈ (jacobiClosure a b).domain :=
        (mem_jacobiClosure_domain_iff_sympForm ha hind hw_adj).mpr ⟨hq, hp⟩
      have hy_eq : y = w + α • extSeed a b ha hind (some r) := by simp [w]
      rw [hy_eq]
      exact Submodule.add_mem_sup hw_dom
        (Submodule.smul_mem _ α (Submodule.subset_span (Set.mem_singleton _)))

/-- Every $T_t$ ($t \in \mathbb{R} \cup \{\infty\}$) is self-adjoint (`besz10.tex:281-287`). -/
theorem isSelfAdjoint_saExt (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (t : Option ℝ) : IsSelfAdjoint (saExt a b ha hind t) := by
  rw [LinearPMap.isSelfAdjoint_def]
  have hle1 : saExt a b ha hind t ≤ (saExt a b ha hind t)† :=
    (isFormalAdjoint_saExt a b ha hind t).le_adjoint (dense_saExt_domain a b ha hind t)
  have hadj_le : (saExt a b ha hind t)† ≤ (jacobiClosure a b)† :=
    LinearPMap.adjoint_antitone (dense_jacobiClosure_domain a b)
      (jacobiClosure_le_saExt a b ha hind t)
  have hle2 : (saExt a b ha hind t)† ≤ saExt a b ha hind t := by
    refine ⟨fun y hy ↦ ?_, fun x y hxy ↦ ?_⟩
    · have hy' : y ∈ (jacobiClosure a b)†.domain := hadj_le.1 hy
      rw [saExt_domain, mem_extDomain_iff_sympForm_extSeed a b ha hind t hy']
      have hval : (saExt a b ha hind t)† ⟨y, hy⟩ = (jacobiClosure a b)† ⟨y, hy'⟩ :=
        hadj_le.2 (x := ⟨y, hy⟩) (y := ⟨y, hy'⟩) rfl
      have hs : extSeed a b ha hind t ∈ (saExt a b ha hind t).domain :=
        Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
      have heq : ⟪(saExt a b ha hind t) ⟨extSeed a b ha hind t, hs⟩, y⟫_ℂ =
          ⟪extSeed a b ha hind t, (saExt a b ha hind t)† ⟨y, hy⟩⟫_ℂ := by
        calc ⟪(saExt a b ha hind t) ⟨extSeed a b ha hind t, hs⟩, y⟫_ℂ
            = star ⟪y, (saExt a b ha hind t) ⟨extSeed a b ha hind t, hs⟩⟫_ℂ :=
                (inner_conj_symm _ _).symm
          _ = star ⟪(saExt a b ha hind t)† ⟨y, hy⟩, extSeed a b ha hind t⟫_ℂ := by
                rw [LinearPMap.adjoint_isFormalAdjoint (dense_saExt_domain a b ha hind t)
                  ⟨y, hy⟩ ⟨extSeed a b ha hind t, hs⟩]
          _ = ⟪extSeed a b ha hind t, (saExt a b ha hind t)† ⟨y, hy⟩⟫_ℂ := inner_conj_symm _ _
      rw [saExt_apply a b ha hind t ⟨extSeed a b ha hind t, hs⟩
        (extSeed_mem_adjoint_domain a b ha hind t), hval] at heq
      rw [sympForm_def]
      exact sub_eq_zero.mpr heq
    · have hx' : (y : ℓ²) ∈ (jacobiClosure a b)†.domain := hxy ▸ hadj_le.1 x.2
      rw [saExt_apply a b ha hind t y hx']
      exact hadj_le.2 (x := x) (y := ⟨(y : ℓ²), hx'⟩) hxy
  exact le_antisymm hle2 hle1

/-- **Complete classification of self-adjoint extensions** (`besz10.tex:281-287`): every
self-adjoint extension $S$ of $T$ equals `saExt a b ha hind t` for some `t : Option ℝ`. -/
theorem eq_saExt_of_le_of_isSelfAdjoint {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) {S : ℓ² →ₗ.[ℂ] ℓ²}
    (hTS : jacobiClosure a b ≤ S) (hS : IsSelfAdjoint S) :
    ∃ t : Option ℝ, S = saExt a b ha hind t := by
  have hS_le_adj : S ≤ (jacobiClosure a b)† := by
    calc S = S† := (LinearPMap.isSelfAdjoint_def.mp hS).symm
      _ ≤ (jacobiClosure a b)† := LinearPMap.adjoint_antitone (dense_jacobiClosure_domain a b) hTS
  have hstrict : ¬ S.domain ≤ (jacobiClosure a b).domain := by
    intro hdom
    have hSeq : S = jacobiClosure a b :=
      (LinearPMap.eq_of_le_of_domain_eq hTS (le_antisymm hdom hTS.1).symm).symm
    have hTsa : IsSelfAdjoint (jacobiClosure a b) := hSeq ▸ hS
    have hTadj : (jacobiClosure a b)† = jacobiClosure a b := LinearPMap.isSelfAdjoint_def.mp hTsa
    have hmem : vecP a b ha hind 0 ∈ (jacobiClosure a b).domain := by
      rw [← hTadj]; exact vecP_mem_adjoint_domain ha hind 0
    exact vecP_notMem_jacobiClosure_domain ha hind 0 hmem
  obtain ⟨y, hyS, hy_notT⟩ := IsConcreteLE.not_le_iff_exists.mp hstrict
  have hy_adj : y ∈ (jacobiClosure a b)†.domain := hS_le_adj.1 hyS
  let u : ℂ := -sympForm a b ⟨vecP a b ha hind 0, vecP_mem_adjoint_domain ha hind 0⟩ ⟨y, hy_adj⟩
  let v : ℂ := sympForm a b ⟨vecQ a b ha hind 0, vecQ_mem_adjoint_domain ha hind 0⟩ ⟨y, hy_adj⟩
  let w : ℓ² := y - u • vecQ a b ha hind 0 - v • vecP a b ha hind 0
  have hw_adj : w ∈ (jacobiClosure a b)†.domain :=
    ((jacobiClosure a b)†.domain.sub_mem
      ((jacobiClosure a b)†.domain.sub_mem hy_adj
        ((jacobiClosure a b)†.domain.smul_mem u (vecQ_mem_adjoint_domain ha hind 0)))
      ((jacobiClosure a b)†.domain.smul_mem v (vecP_mem_adjoint_domain ha hind 0)))
  have hw_mk : (⟨w, hw_adj⟩ : (jacobiClosure a b)†.domain) =
      ⟨y, hy_adj⟩ + (-u) • ⟨vecQ a b ha hind 0, vecQ_mem_adjoint_domain ha hind 0⟩ +
        (-v) • ⟨vecP a b ha hind 0, vecP_mem_adjoint_domain ha hind 0⟩ := by
    ext n; simp [w, sub_eq_add_neg]
  have hw_dom : w ∈ (jacobiClosure a b).domain := by
    rw [mem_jacobiClosure_domain_iff_sympForm ha hind hw_adj]
    refine ⟨?_, ?_⟩
    · rw [hw_mk, sympForm_add_right, sympForm_add_right, sympForm_smul_right, sympForm_smul_right,
        sympForm_vecQ_zero_vecQ, sympForm_vecQ_zero_vecP, nevA_self, nevC_self]
      dsimp only [v]
      ring
    · rw [hw_mk, sympForm_add_right, sympForm_add_right, sympForm_smul_right, sympForm_smul_right,
        sympForm_vecP_zero_vecQ, sympForm_vecP_zero_vecP, nevB_self, nevD_self]
      dsimp only [u]
      ring
  have hy_eq : y = w + u • vecQ a b ha hind 0 + v • vecP a b ha hind 0 := by
    dsimp only [w]
    abel
  have hwS : w ∈ S.domain := hTS.1 hw_dom
  have hy_symm : sympForm a b ⟨y, hy_adj⟩ ⟨y, hy_adj⟩ = 0 := by
    rw [sympForm_def]
    have hval : (jacobiClosure a b)† ⟨y, hy_adj⟩ = S ⟨y, hyS⟩ :=
      (hS_le_adj.2 (x := ⟨y, hyS⟩) (y := ⟨y, hy_adj⟩) rfl).symm
    rw [hval]
    exact sub_eq_zero.mpr (hS.isFormalAdjoint ⟨y, hyS⟩ ⟨y, hyS⟩)
  have hrem_adj : u • vecQ a b ha hind 0 + v • vecP a b ha hind 0 ∈ (jacobiClosure a b)†.domain :=
    (jacobiClosure a b)†.domain.add_mem
      ((jacobiClosure a b)†.domain.smul_mem u (vecQ_mem_adjoint_domain ha hind 0))
      ((jacobiClosure a b)†.domain.smul_mem v (vecP_mem_adjoint_domain ha hind 0))
  have hw_adj' :=
    ((jacobiClosure_isFormalAdjoint a b).le_adjoint (dense_jacobiClosure_domain a b)).1 hw_dom
  have hy_mk : (⟨y, hy_adj⟩ : (jacobiClosure a b)†.domain) =
      ⟨w, hw_adj'⟩ + ⟨u • vecQ a b ha hind 0 + v • vecP a b ha hind 0, hrem_adj⟩ := by
    ext n; simp [hy_eq, add_assoc]
  have hrem_symm : sympForm a b ⟨u • vecQ a b ha hind 0 + v • vecP a b ha hind 0, hrem_adj⟩
      ⟨u • vecQ a b ha hind 0 + v • vecP a b ha hind 0, hrem_adj⟩ = 0 := by
    have h1 := hy_symm
    have hw1 : sympForm a b ⟨w, hw_adj'⟩ ⟨w, hw_adj'⟩ = 0 := by
      simpa only [Subtype.mk.injEq] using sympForm_eq_zero_of_mem_domain a b hw_dom ⟨w, hw_adj'⟩
    have hw2 : sympForm a b ⟨w, hw_adj'⟩
        ⟨u • vecQ a b ha hind 0 + v • vecP a b ha hind 0, hrem_adj⟩ = 0 := by
      rw [sympForm_conj_symm]
      have h := sympForm_eq_zero_of_mem_domain a b hw_dom
        ⟨u • vecQ a b ha hind 0 + v • vecP a b ha hind 0, hrem_adj⟩
      have h' : sympForm a b
          ⟨u • vecQ a b ha hind 0 + v • vecP a b ha hind 0, hrem_adj⟩ ⟨w, hw_adj'⟩ = 0 := by
        simpa only [Subtype.mk.injEq] using h
      rw [h', star_zero, neg_zero]
    have hw3 : sympForm a b
        ⟨u • vecQ a b ha hind 0 + v • vecP a b ha hind 0, hrem_adj⟩ ⟨w, hw_adj'⟩ = 0 := by
      simpa only [Subtype.mk.injEq] using sympForm_eq_zero_of_mem_domain a b hw_dom
        ⟨u • vecQ a b ha hind 0 + v • vecP a b ha hind 0, hrem_adj⟩
    rw [hy_mk, sympForm_add_left, sympForm_add_right, sympForm_add_right,
      hw1, hw2, hw3] at h1
    simpa using h1
  have hrem_mk : (⟨u • vecQ a b ha hind 0 + v • vecP a b ha hind 0, hrem_adj⟩ :
        (jacobiClosure a b)†.domain) =
      u • ⟨vecQ a b ha hind 0, vecQ_mem_adjoint_domain ha hind 0⟩ +
        v • ⟨vecP a b ha hind 0, vecP_mem_adjoint_domain ha hind 0⟩ := rfl
  rw [hrem_mk] at hrem_symm
  simp only [sympForm_add_left, sympForm_add_right, sympForm_smul_left, sympForm_smul_right,
    sympForm_vecQ_zero_vecQ, sympForm_vecQ_zero_vecP, sympForm_vecP_zero_vecQ,
    sympForm_vecP_zero_vecP, nevA_self, nevC_self, nevB_self, nevD_self] at hrem_symm
  have huv_im : (star u * v).im = 0 := by
    have hconj : star u * v = star v * u := by linear_combination hrem_symm
    have hself : star (star u * v) = star u * v := by
      calc star (star u * v) = star v * star (star u) := star_mul _ _
        _ = star v * u := by rw [star_star]
        _ = star u * v := hconj.symm
    exact Complex.conj_eq_iff_im.mp hself
  by_cases hu0 : u = 0
  · refine ⟨none, ?_⟩
    have hv0 : v ≠ 0 := by
      intro hv0
      apply hy_notT
      simpa [hy_eq, hu0, hv0] using hw_dom
    have hp_mem : vecP a b ha hind 0 ∈ S.domain := by
      have hdiff : v • vecP a b ha hind 0 ∈ S.domain := by
        have heq : v • vecP a b ha hind 0 = y - w := by simp [hy_eq, hu0]
        rw [heq]
        exact S.domain.sub_mem hyS hwS
      simpa [hv0] using S.domain.smul_mem v⁻¹ hdiff
    have hle_ext : saExt a b ha hind none ≤ S := by
      refine ⟨sup_le hTS.1 (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hp_mem)),
        fun x z hxz ↦ ?_⟩
      rw [saExt_apply]
      exact (hS_le_adj.2 (x := z) (y := ⟨x.1, extDomain_le_adjoint_domain a b ha hind none x.2⟩)
        hxz.symm).symm
    exact ((isSelfAdjoint_saExt a b ha hind none).eq_of_le hS hle_ext).symm
  · let r : ℝ := (v / u).re
    have hr_eq : (r : ℂ) = v / u := by
      have him : (v / u).im = 0 := by
        have hdiv : v / u = (star u * v) / ((‖u‖ ^ 2 : ℝ) : ℂ) := by
          have hnorm : ((‖u‖ ^ 2 : ℝ) : ℂ) = star u * u := by
            rw [Complex.ofReal_pow, RCLike.star_def]
            exact (Complex.conj_mul' u).symm
          have hu_conj : star u ≠ 0 := star_ne_zero.mpr hu0
          rw [hnorm]
          field_simp [hu0, hu_conj]
        rw [hdiv, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_im,
          Complex.ofReal_re, huv_im, mul_zero, zero_mul, add_zero]
      exact Complex.ext rfl him.symm
    refine ⟨some r, ?_⟩
    have hseed_mem : extSeed a b ha hind (some r) ∈ S.domain := by
      have hdiff : u • extSeed a b ha hind (some r) ∈ S.domain := by
        have heq : u • extSeed a b ha hind (some r) = y - w := by
          rw [extSeed_some, smul_add, smul_smul, hr_eq, mul_div_cancel₀ _ hu0, hy_eq]
          abel
        rw [heq]
        exact S.domain.sub_mem hyS hwS
      simpa [hu0] using S.domain.smul_mem u⁻¹ hdiff
    have hle_ext : saExt a b ha hind (some r) ≤ S := by
      refine ⟨sup_le hTS.1 (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hseed_mem)),
        fun x z hxz ↦ ?_⟩
      rw [saExt_apply]
      exact (hS_le_adj.2 (x := z)
        (y := ⟨x.1, extDomain_le_adjoint_domain a b ha hind (some r) x.2⟩) hxz.symm).symm
    exact ((isSelfAdjoint_saExt a b ha hind (some r)).eq_of_le hS hle_ext).symm

theorem saExt_injective (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) :
    Function.Injective (saExt a b ha hind) := by
  intro t₁ t₂ h
  have hdom : extDomain a b ha hind t₁ = extDomain a b ha hind t₂ := by
    simpa only [saExt_domain] using congrArg LinearPMap.domain h
  have hmem : extSeed a b ha hind t₁ ∈ extDomain a b ha hind t₂ := by
    rw [← hdom]
    exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
  have hω : sympForm a b
      ⟨extSeed a b ha hind t₂, extSeed_mem_adjoint_domain a b ha hind t₂⟩
      ⟨extSeed a b ha hind t₁, extSeed_mem_adjoint_domain a b ha hind t₁⟩ = 0 :=
    (mem_extDomain_iff_sympForm_extSeed a b ha hind t₂
      (extSeed_mem_adjoint_domain a b ha hind t₁)).mp hmem
  cases t₁ with
  | none =>
    cases t₂ with
    | none => rfl
    | some r₂ =>
      have hmk1 : (⟨extSeed a b ha hind none,
            extSeed_mem_adjoint_domain a b ha hind none⟩ : (jacobiClosure a b)†.domain) =
          ⟨vecP a b ha hind 0, vecP_mem_adjoint_domain ha hind 0⟩ := rfl
      rw [sympForm_extSeed_eq, hmk1] at hω
      dsimp only at hω
      rw [sympForm_vecQ_zero_vecP, sympForm_vecP_zero_vecP, nevC_self, nevD_self,
        mul_zero, add_zero] at hω
      exact absurd hω one_ne_zero
  | some r₁ =>
    cases t₂ with
    | none =>
      have hmk1 : (⟨extSeed a b ha hind (some r₁),
            extSeed_mem_adjoint_domain a b ha hind (some r₁)⟩ : (jacobiClosure a b)†.domain) =
          ⟨vecQ a b ha hind 0, vecQ_mem_adjoint_domain ha hind 0⟩ +
            (r₁ : ℂ) • ⟨vecP a b ha hind 0, vecP_mem_adjoint_domain ha hind 0⟩ := rfl
      rw [sympForm_extSeed_eq, hmk1] at hω
      dsimp only at hω
      rw [sympForm_add_right, sympForm_smul_right, sympForm_vecP_zero_vecQ,
        sympForm_vecP_zero_vecP, nevB_self, nevD_self, mul_zero, add_zero] at hω
      exact absurd hω (neg_ne_zero.mpr one_ne_zero)
    | some r₂ =>
      rw [sympForm_extSeed_eq] at hω
      dsimp only at hω
      have hmk : (⟨extSeed a b ha hind (some r₁),
            extSeed_mem_adjoint_domain a b ha hind (some r₁)⟩ : (jacobiClosure a b)†.domain) =
          ⟨vecQ a b ha hind 0, vecQ_mem_adjoint_domain ha hind 0⟩ +
            (r₁ : ℂ) • ⟨vecP a b ha hind 0, vecP_mem_adjoint_domain ha hind 0⟩ := rfl
      rw [hmk] at hω
      simp only [sympForm_add_right, sympForm_smul_right,
        sympForm_vecQ_zero_vecQ, sympForm_vecQ_zero_vecP, sympForm_vecP_zero_vecQ,
        sympForm_vecP_zero_vecP, nevA_self, nevC_self, nevB_self, nevD_self] at hω
      have hsub : ((r₁ : ℂ) - (r₂ : ℂ)) = 0 := by linear_combination hω
      have hr : r₁ = r₂ := Complex.ofReal_injective (sub_eq_zero.mp hsub)
      rw [hr]

/-! ### Characteristic Denominators on $\mathbb{C} \setminus \mathbb{R}$ -/

lemma sympForm_extSeed_vecP_eq (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (t : Option ℝ) (z : ℂ) :
    sympForm a b ⟨extSeed a b ha hind t, extSeed_mem_adjoint_domain a b ha hind t⟩
      ⟨vecP a b ha hind z, vecP_mem_adjoint_domain ha hind z⟩ =
      match t with
      | some r => -(nevB1 a b ha hind z + (r : ℂ) * nevD1 a b ha hind z)
      | none => -nevD1 a b ha hind z := by
  rw [sympForm_extSeed_eq]
  cases t with
  | none =>
    rw [sympForm_vecP_zero_vecP, nevD_swap, nevD1_def]
  | some r =>
    rw [sympForm_vecQ_zero_vecP, sympForm_vecP_zero_vecP, nevC_swap, nevD_swap, nevB1_def,
      nevD1_def]
    ring

lemma sympForm_extSeed_vecQ_eq (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (t : Option ℝ) (z : ℂ) :
    sympForm a b ⟨extSeed a b ha hind t, extSeed_mem_adjoint_domain a b ha hind t⟩
      ⟨vecQ a b ha hind z, vecQ_mem_adjoint_domain ha hind z⟩ =
      match t with
      | some r => -(nevA1 a b ha hind z + (r : ℂ) * nevC1 a b ha hind z)
      | none => -nevC1 a b ha hind z := by
  rw [sympForm_extSeed_eq]
  cases t with
  | none =>
    rw [sympForm_vecP_zero_vecQ, nevB_swap, nevC1_def]
  | some r =>
    rw [sympForm_vecQ_zero_vecQ, sympForm_vecP_zero_vecQ, nevA_swap, nevB_swap, nevA1_def,
      nevC1_def]
    ring

theorem sympForm_extSeed_vecP_ne_zero_of_im_ne_zero (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (t : Option ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    sympForm a b ⟨extSeed a b ha hind t, extSeed_mem_adjoint_domain a b ha hind t⟩
      ⟨vecP a b ha hind z, vecP_mem_adjoint_domain ha hind z⟩ ≠ 0 := by
  intro h0
  have hmem : vecP a b ha hind z ∈ (saExt a b ha hind t).domain := by
    rw [saExt_domain, mem_extDomain_iff_sympForm_extSeed a b ha hind t
      (vecP_mem_adjoint_domain ha hind z)]
    exact h0
  have heig : saExt a b ha hind t ⟨vecP a b ha hind z, hmem⟩ = z • vecP a b ha hind z := by
    rw [saExt_apply a b ha hind t ⟨vecP a b ha hind z, hmem⟩
      (vecP_mem_adjoint_domain ha hind z)]
    exact adjoint_jacobiClosure_vecP ha hind z
  have hz' : RCLike.im z ≠ 0 := by simpa using hz
  have hzero := (isFormalAdjoint_saExt a b ha hind t).eq_zero_of_apply_eq_smul hz' heig
  exact vecP_ne_zero a b ha hind z hzero

theorem nevB1_add_mul_nevD1_ne_zero_of_im_ne_zero (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (r : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    nevB1 a b ha hind z + (r : ℂ) * nevD1 a b ha hind z ≠ 0 := by
  have h := sympForm_extSeed_vecP_ne_zero_of_im_ne_zero a b ha hind (some r) hz
  rw [sympForm_extSeed_vecP_eq] at h
  exact neg_ne_zero.mp h

theorem nevD1_ne_zero_of_im_ne_zero (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) {z : ℂ} (hz : z.im ≠ 0) :
    nevD1 a b ha hind z ≠ 0 := by
  have h := sympForm_extSeed_vecP_ne_zero_of_im_ne_zero a b ha hind none hz
  rw [sympForm_extSeed_vecP_eq] at h
  exact neg_ne_zero.mp h

end Papers.arxiv_2510_04690

end
