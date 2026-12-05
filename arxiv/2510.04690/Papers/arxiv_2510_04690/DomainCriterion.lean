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

public import Papers.arxiv_2510_04690.Nevanlinna

/-!
# Symplectic Boundary Form, Theorem `thm:pqmain`, and Concrete Domain Subspaces

This module formalizes the symplectic boundary characterization of $D(T)$ inside $D(T^*)$,
Theorem `thm:pqmain` (`besz10.tex:168-179`), and the concrete subspaces $P, Q, M, P(v_0), Q(v_0),
M(v_0)$ (`eq:P`–`eq:M`, `besz10.tex:182-195`).

## Main declarations

* `Papers.arxiv_2510_04690.sympForm`,
  `Papers.arxiv_2510_04690.mem_jacobiClosure_domain_iff_sympForm`: symplectic boundary pairing
  characterizing $D(T)$ inside $D(T^*)$.
* `Papers.arxiv_2510_04690.vecP_notMem_jacobiClosure_domain`,
  `Papers.arxiv_2510_04690.vecQ_notMem_jacobiClosure_domain`,
  `Papers.arxiv_2510_04690.vecP_add_smul_vecP_mem_domain_iff`,
  `Papers.arxiv_2510_04690.vecQ_add_smul_vecQ_mem_domain_iff`,
  `Papers.arxiv_2510_04690.vecP_add_smul_vecQ_mem_domain_iff`,
  `Papers.arxiv_2510_04690.vecP_add_smul_vecQ_self_notMem_domain`: Theorem `thm:pqmain`.
* `Papers.arxiv_2510_04690.subspaceP`, `Papers.arxiv_2510_04690.subspaceQ`,
  `Papers.arxiv_2510_04690.subspaceM`, `Papers.arxiv_2510_04690.subspaceP_at`,
  `Papers.arxiv_2510_04690.subspaceQ_at`, `Papers.arxiv_2510_04690.subspaceM_at`.

## Source correspondence

Corresponds to `besz10.tex` (`arXiv:2510.04690`):
* Theorem `thm:pqmain` (`besz10.tex:168-179`).
* Concrete subspaces `eq:P`–`eq:M` (`besz10.tex:182-195`).

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_04690

open MeasureTheory Polynomial JacobiOperator Filter
open scoped ENNReal InnerProductSpace LinearPMap Topology

local notation "ℓ²" => lp (fun _ : ℕ ↦ ℂ) 2

/-! ### Symplectic Boundary Form and Domain Characterization -/

/-- The symplectic boundary form $\omega(x, y) = \langle T^* x, y\rangle - \langle x, T^* y\rangle$
on $D(T^*)$. -/
def sympForm (a b : ℕ → ℝ) (x y : (jacobiClosure a b)†.domain) : ℂ :=
  ⟪(jacobiClosure a b)† x, (y : ℓ²)⟫_ℂ - ⟪(x : ℓ²), (jacobiClosure a b)† y⟫_ℂ

lemma sympForm_def (a b : ℕ → ℝ) (x y : (jacobiClosure a b)†.domain) :
    sympForm a b x y =
      ⟪(jacobiClosure a b)† x, (y : ℓ²)⟫_ℂ - ⟪(x : ℓ²), (jacobiClosure a b)† y⟫_ℂ := by
  rfl

lemma sympForm_add_right (a b : ℕ → ℝ) (x y z : (jacobiClosure a b)†.domain) :
    sympForm a b x (y + z) = sympForm a b x y + sympForm a b x z := by
  simp only [sympForm_def, LinearPMap.map_add, Submodule.coe_add, inner_add_right]
  ring

lemma sympForm_smul_right (a b : ℕ → ℝ) (c : ℂ) (x y : (jacobiClosure a b)†.domain) :
    sympForm a b x (c • y) = c * sympForm a b x y := by
  simp only [sympForm_def, LinearPMap.map_smul, Submodule.coe_smul, inner_smul_right]
  ring

lemma sympForm_add_left (a b : ℕ → ℝ) (x y z : (jacobiClosure a b)†.domain) :
    sympForm a b (x + y) z = sympForm a b x z + sympForm a b y z := by
  simp only [sympForm_def, LinearPMap.map_add, Submodule.coe_add, inner_add_left]
  ring

lemma sympForm_smul_left (a b : ℕ → ℝ) (c : ℂ) (x y : (jacobiClosure a b)†.domain) :
    sympForm a b (c • x) y = star c * sympForm a b x y := by
  simp only [sympForm_def, LinearPMap.map_smul, Submodule.coe_smul, inner_smul_left,
    RCLike.star_def]
  ring

lemma sympForm_conj_symm (a b : ℕ → ℝ) (x y : (jacobiClosure a b)†.domain) :
    sympForm a b y x = -star (sympForm a b x y) := by
  simp only [sympForm_def, RCLike.star_def, map_sub, inner_conj_symm]
  ring

lemma sympForm_eq_zero_of_mem_domain (a b : ℕ → ℝ) {x : ℓ²} (hx : x ∈ (jacobiClosure a b).domain)
    (y : (jacobiClosure a b)†.domain) :
    sympForm a b y ⟨x, (jacobiClosure_isFormalAdjoint a b).le_adjoint
      (dense_jacobiClosure_domain a b) |>.1 hx⟩ = 0 := by
  have hx' : x ∈ (jacobiClosure a b)†.domain :=
    (jacobiClosure_isFormalAdjoint a b).le_adjoint (dense_jacobiClosure_domain a b) |>.1 hx
  have hadj := LinearPMap.adjoint_isFormalAdjoint (dense_jacobiClosure_domain a b) y ⟨x, hx⟩
  have hval : (jacobiClosure a b)† ⟨x, hx'⟩ = jacobiClosure a b ⟨x, hx⟩ :=
    ((jacobiClosure_isFormalAdjoint a b).le_adjoint (dense_jacobiClosure_domain a b)).2
      (x := ⟨x, hx⟩) (y := ⟨x, hx'⟩) rfl |>.symm
  rw [sympForm_def, hval, sub_eq_zero, hadj]

lemma sympForm_vecP_zero_vecP (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (u : ℂ) :
    sympForm a b ⟨vecP a b ha hind 0, vecP_mem_adjoint_domain ha hind 0⟩
      ⟨vecP a b ha hind u, vecP_mem_adjoint_domain ha hind u⟩ = nevD a b ha hind 0 u := by
  rw [sympForm_def, adjoint_jacobiClosure_vecP, adjoint_jacobiClosure_vecP, zero_smul,
    inner_zero_left, zero_sub, inner_smul_right]
  have hconj : conjVec (vecP a b ha hind 0) = vecP a b ha hind 0 := by
    rw [conjVec_vecP, star_zero]
  rw [nevD_def, hconj, zero_sub]
  ring

private lemma inner_single_zero (x : ℓ²) :
    ⟪lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ), x⟫_ℂ = x 0 := by
  rw [lp.inner_single_left, RCLike.inner_apply, map_one, mul_one]

private lemma inner_single_zero_right (x : ℓ²) :
    ⟪x, lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)⟫_ℂ = starRingEnd ℂ (x 0) := by
  rw [lp.inner_single_right, RCLike.inner_apply, one_mul]

lemma sympForm_vecQ_zero_vecP (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (u : ℂ) :
    sympForm a b ⟨vecQ a b ha hind 0, vecQ_mem_adjoint_domain ha hind 0⟩
      ⟨vecP a b ha hind u, vecP_mem_adjoint_domain ha hind u⟩ = nevC a b ha hind 0 u := by
  rw [sympForm_def, adjoint_jacobiClosure_vecQ, adjoint_jacobiClosure_vecP, zero_smul, add_zero,
    inner_smul_right, inner_single_zero]
  dsimp only
  rw [vecP_apply, orthoPoly_zero, aeval_one]
  have hconj : conjVec (vecQ a b ha hind 0) = vecQ a b ha hind 0 := by
    rw [conjVec_vecQ, star_zero]
  rw [nevC_def, hconj, zero_sub]
  ring

lemma sympForm_vecP_zero_vecQ (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (u : ℂ) :
    sympForm a b ⟨vecP a b ha hind 0, vecP_mem_adjoint_domain ha hind 0⟩
      ⟨vecQ a b ha hind u, vecQ_mem_adjoint_domain ha hind u⟩ = nevB a b ha hind 0 u := by
  rw [sympForm_def, adjoint_jacobiClosure_vecP, adjoint_jacobiClosure_vecQ, zero_smul,
    inner_zero_left, zero_sub, inner_add_right, inner_smul_right, inner_single_zero_right]
  dsimp only
  rw [vecP_apply, orthoPoly_zero, aeval_one, map_one]
  have hconj : conjVec (vecP a b ha hind 0) = vecP a b ha hind 0 := by
    rw [conjVec_vecP, star_zero]
  rw [nevB_def, hconj, zero_sub]
  ring

lemma sympForm_vecQ_zero_vecQ (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (u : ℂ) :
    sympForm a b ⟨vecQ a b ha hind 0, vecQ_mem_adjoint_domain ha hind 0⟩
      ⟨vecQ a b ha hind u, vecQ_mem_adjoint_domain ha hind u⟩ = nevA a b ha hind 0 u := by
  rw [sympForm_def, adjoint_jacobiClosure_vecQ, adjoint_jacobiClosure_vecQ, zero_smul, add_zero,
    inner_add_right, inner_smul_right, inner_single_zero, inner_single_zero_right]
  dsimp only
  simp only [vecQ_apply, secondKindPoly_zero, map_zero, zero_sub]
  have hconj : conjVec (vecQ a b ha hind 0) = vecQ a b ha hind 0 := by
    rw [conjVec_vecQ, star_zero]
  rw [nevA_def, hconj, zero_sub]
  ring

private lemma exists_smul_vecP_of_mem_deficiencySubspace {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) {z : ℂ} {u : ℓ²}
    (hu : u ∈ (jacobiClosure a b).deficiencySubspace z) :
    ∃ α : ℂ, u = α • vecP a b ha hind z := by
  refine ⟨u 0, ?_⟩
  ext n
  have hform := (mem_deficiencySubspace_jacobiClosure_iff a b z u).mp hu
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, vecP_apply,
    eq_smul_orthoPoly_of_halfLineFormalDiff_eq_smul (fun k ↦ (ha k).ne') hform n]

/-- A vector $x \in D(T^*)$ lies in $D(T)$ if and only if its symplectic boundary pairings with
$\mathfrak{q}_0$ and $\mathfrak{p}_0$ both vanish. -/
theorem mem_jacobiClosure_domain_iff_sympForm {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) {x : ℓ²} (hx : x ∈ (jacobiClosure a b)†.domain) :
    x ∈ (jacobiClosure a b).domain ↔
      sympForm a b ⟨vecQ a b ha hind 0, vecQ_mem_adjoint_domain ha hind 0⟩ ⟨x, hx⟩ = 0 ∧
      sympForm a b ⟨vecP a b ha hind 0, vecP_mem_adjoint_domain ha hind 0⟩ ⟨x, hx⟩ = 0 := by
  constructor
  · intro hx_dom
    have hq := sympForm_eq_zero_of_mem_domain a b hx_dom
      ⟨vecQ a b ha hind 0, vecQ_mem_adjoint_domain ha hind 0⟩
    have hp := sympForm_eq_zero_of_mem_domain a b hx_dom
      ⟨vecP a b ha hind 0, vecP_mem_adjoint_domain ha hind 0⟩
    exact ⟨by simpa only [Subtype.mk.injEq] using hq,
      by simpa only [Subtype.mk.injEq] using hp⟩
  · rintro ⟨hq0, hp0⟩
    obtain ⟨⟨x₀, uPlus, uMinus⟩, hdecomp, _⟩ :=
      LinearPMap.existsUnique_decomp_adjoint_domain (dense_jacobiClosure_domain a b)
        (jacobiClosure_isFormalAdjoint a b) (jacobiClosure_isClosed a b) ⟨x, hx⟩
    dsimp only at hdecomp
    obtain ⟨α, hα⟩ := exists_smul_vecP_of_mem_deficiencySubspace ha hind uPlus.2
    obtain ⟨β, hβ⟩ := exists_smul_vecP_of_mem_deficiencySubspace ha hind uMinus.2
    have hx₀_adj : (x₀ : ℓ²) ∈ (jacobiClosure a b)†.domain :=
      (jacobiClosure_isFormalAdjoint a b).le_adjoint (dense_jacobiClosure_domain a b) |>.1 x₀.2
    have hsplit : (⟨x, hx⟩ : (jacobiClosure a b)†.domain) =
        ⟨(x₀ : ℓ²), hx₀_adj⟩ +
          α • ⟨vecP a b ha hind Complex.I, vecP_mem_adjoint_domain ha hind Complex.I⟩ +
          β • ⟨vecP a b ha hind (-Complex.I), vecP_mem_adjoint_domain ha hind (-Complex.I)⟩ := by
      ext n
      have hn := congrArg (fun v : ℓ² ↦ v n) hdecomp
      simpa only [Submodule.coe_add, Submodule.coe_smul, lp.coeFn_add, lp.coeFn_smul,
        Pi.add_apply, Pi.smul_apply, hα, hβ] using hn
    have hqx₀ : sympForm a b ⟨vecQ a b ha hind 0, vecQ_mem_adjoint_domain ha hind 0⟩
        ⟨(x₀ : ℓ²), hx₀_adj⟩ = 0 :=
      sympForm_eq_zero_of_mem_domain a b x₀.2 _
    have hpx₀ : sympForm a b ⟨vecP a b ha hind 0, vecP_mem_adjoint_domain ha hind 0⟩
        ⟨(x₀ : ℓ²), hx₀_adj⟩ = 0 :=
      sympForm_eq_zero_of_mem_domain a b x₀.2 _
    have eq1 : α * nevC a b ha hind 0 Complex.I + β * nevC a b ha hind 0 (-Complex.I) = 0 := by
      rw [hsplit, sympForm_add_right, sympForm_add_right, sympForm_smul_right, sympForm_smul_right,
        hqx₀, zero_add, sympForm_vecQ_zero_vecP, sympForm_vecQ_zero_vecP] at hq0
      exact hq0
    have eq2 : α * nevD a b ha hind 0 Complex.I + β * nevD a b ha hind 0 (-Complex.I) = 0 := by
      rw [hsplit, sympForm_add_right, sympForm_add_right, sympForm_smul_right, sympForm_smul_right,
        hpx₀, zero_add, sympForm_vecP_zero_vecP, sympForm_vecP_zero_vecP] at hp0
      exact hp0
    have hdet_eq : nevC a b ha hind 0 Complex.I * nevD a b ha hind 0 (-Complex.I) -
        nevC a b ha hind 0 (-Complex.I) * nevD a b ha hind 0 Complex.I =
        nevD a b ha hind Complex.I (-Complex.I) := by
      rw [nevD_comp a b ha hind Complex.I 0 (-Complex.I), nevD_swap a b ha hind 0 Complex.I,
        nevB_swap a b ha hind 0 Complex.I]
      ring
    have hdet_ne : nevD a b ha hind Complex.I (-Complex.I) ≠ 0 := by
      rw [nevD_def, conjVec_vecP, show star Complex.I = -Complex.I by simp,
        inner_self_eq_norm_sq_to_K]
      have h1 : (1 : ℝ) ≤ ‖vecP a b ha hind (-Complex.I)‖ := one_le_norm_vecP a b ha hind _
      have hnorm_ne : (‖vecP a b ha hind (-Complex.I)‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (by linarith)
      refine mul_ne_zero ?_ (pow_ne_zero 2 hnorm_ne)
      rw [sub_neg_eq_add, ← two_mul]
      exact mul_ne_zero two_ne_zero Complex.I_ne_zero
    have hα0 : α = 0 := by
      have hlin : α * nevD a b ha hind Complex.I (-Complex.I) = 0 := by
        linear_combination (norm := ring) hdet_eq.symm * α +
          nevD a b ha hind 0 (-Complex.I) * eq1 - nevC a b ha hind 0 (-Complex.I) * eq2
      exact (mul_eq_zero.mp hlin).resolve_right hdet_ne
    have hβ0 : β = 0 := by
      have hlin : β * nevD a b ha hind Complex.I (-Complex.I) = 0 := by
        linear_combination (norm := ring) hdet_eq.symm * β -
          nevD a b ha hind 0 Complex.I * eq1 + nevC a b ha hind 0 Complex.I * eq2
      exact (mul_eq_zero.mp hlin).resolve_right hdet_ne
    have hx_eq : x = (x₀ : ℓ²) := by
      simpa only [hα, hβ, hα0, hβ0, zero_smul, add_zero] using hdecomp
    rw [hx_eq]
    exact x₀.2

/-! ### Theorem `thm:pqmain` (`besz10.tex:168-179`) -/

/-- **Theorem `thm:pqmain` (first part)** (`besz10.tex:168`): $\mathfrak{p}_z \notin D(T)$ for all
$z \in \mathbb{C}$. -/
theorem vecP_notMem_jacobiClosure_domain {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (z : ℂ) :
    vecP a b ha hind z ∉ (jacobiClosure a b).domain := by
  intro hz
  obtain ⟨hc, hd⟩ := (mem_jacobiClosure_domain_iff_sympForm ha hind
    (vecP_mem_adjoint_domain ha hind z)).mp hz
  rw [sympForm_vecQ_zero_vecP] at hc
  rw [sympForm_vecP_zero_vecP] at hd
  have hdet := nevA_mul_nevD_sub_nevB_mul_nevC a b ha hind 0 z
  rw [hd, hc, mul_zero, mul_zero, sub_zero] at hdet
  exact zero_ne_one hdet

/-- **Theorem `thm:pqmain` (first part)** (`besz10.tex:168`): $\mathfrak{q}_z \notin D(T)$ for all
$z \in \mathbb{C}$. -/
theorem vecQ_notMem_jacobiClosure_domain {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (z : ℂ) :
    vecQ a b ha hind z ∉ (jacobiClosure a b).domain := by
  intro hz
  obtain ⟨ha0, hb0⟩ := (mem_jacobiClosure_domain_iff_sympForm ha hind
    (vecQ_mem_adjoint_domain ha hind z)).mp hz
  rw [sympForm_vecQ_zero_vecQ] at ha0
  rw [sympForm_vecP_zero_vecQ] at hb0
  have hdet := nevA_mul_nevD_sub_nevB_mul_nevC a b ha hind 0 z
  rw [ha0, hb0, zero_mul, zero_mul, sub_zero] at hdet
  exact zero_ne_one hdet

private lemma twoByTwo_elim_iff {A₀ B₀ C₀ D₀ x y : ℂ} (hdet : A₀ * D₀ - B₀ * C₀ = 1) :
    (x = 0 ∧ y = 0) ↔ (-D₀ * x + C₀ * y = 0 ∧ -B₀ * x + A₀ * y = 0) := by
  constructor
  · rintro ⟨rfl, rfl⟩; simp
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · linear_combination (norm := ring) -hdet * x - A₀ * h1 + C₀ * h2
    · linear_combination (norm := ring) -hdet * y - B₀ * h1 + D₀ * h2

private lemma symp_pair_vecP_add_smul_vecP {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (u v α : ℂ) :
    vecP a b ha hind u + α • vecP a b ha hind v ∈ (jacobiClosure a b).domain ↔
      nevD a b ha hind u v = 0 ∧ α = nevB a b ha hind u v := by
  have hmem : vecP a b ha hind u + α • vecP a b ha hind v ∈ (jacobiClosure a b)†.domain :=
    (jacobiClosure a b)†.domain.add_mem (vecP_mem_adjoint_domain ha hind u)
      ((jacobiClosure a b)†.domain.smul_mem α (vecP_mem_adjoint_domain ha hind v))
  rw [mem_jacobiClosure_domain_iff_sympForm ha hind hmem]
  have hmk : (⟨vecP a b ha hind u + α • vecP a b ha hind v, hmem⟩ : (jacobiClosure a b)†.domain) =
      ⟨vecP a b ha hind u, vecP_mem_adjoint_domain ha hind u⟩ +
        α • ⟨vecP a b ha hind v, vecP_mem_adjoint_domain ha hind v⟩ := rfl
  rw [hmk, sympForm_add_right, sympForm_smul_right, sympForm_add_right, sympForm_smul_right,
    sympForm_vecQ_zero_vecP, sympForm_vecQ_zero_vecP,
    sympForm_vecP_zero_vecP, sympForm_vecP_zero_vecP]
  have hdet := nevA_mul_nevD_sub_nevB_mul_nevC a b ha hind 0 v
  rw [twoByTwo_elim_iff hdet]
  have h1 : -nevD a b ha hind 0 v * (nevC a b ha hind 0 u + α * nevC a b ha hind 0 v) +
      nevC a b ha hind 0 v * (nevD a b ha hind 0 u + α * nevD a b ha hind 0 v) =
      -nevD a b ha hind u v := by
    rw [nevD_comp a b ha hind u 0 v, nevD_swap a b ha hind 0 u, nevB_swap a b ha hind 0 u]
    ring
  have h2 : -nevB a b ha hind 0 v * (nevC a b ha hind 0 u + α * nevC a b ha hind 0 v) +
      nevA a b ha hind 0 v * (nevD a b ha hind 0 u + α * nevD a b ha hind 0 v) =
      α - nevB a b ha hind u v := by
    rw [nevB_comp a b ha hind u 0 v, nevD_swap a b ha hind 0 u, nevB_swap a b ha hind 0 u]
    linear_combination (norm := ring) α * hdet
  rw [h1, h2, neg_eq_zero, sub_eq_zero]

/-- **Theorem `thm:pqmain` (i)** (`besz10.tex:172-173`): $\mathfrak{p}_u + \alpha \mathfrak{p}_v
\in D(T)$ for some $\alpha$ iff $D(u, v) = 0$, and then $\alpha = B(u, v)$ uniquely. -/
theorem vecP_add_smul_vecP_mem_domain_iff {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (u v : ℂ) :
    (∃ α : ℂ, vecP a b ha hind u + α • vecP a b ha hind v ∈ (jacobiClosure a b).domain) ↔
      nevD a b ha hind u v = 0 := by
  constructor
  · rintro ⟨α, hα⟩
    exact ((symp_pair_vecP_add_smul_vecP ha hind u v α).mp hα).1
  · intro hD
    exact ⟨nevB a b ha hind u v, (symp_pair_vecP_add_smul_vecP ha hind u v _).mpr ⟨hD, rfl⟩⟩

theorem eq_nevB_of_vecP_add_smul_vecP_mem_domain {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) {u v α : ℂ}
    (hmem : vecP a b ha hind u + α • vecP a b ha hind v ∈ (jacobiClosure a b).domain) :
    α = nevB a b ha hind u v :=
  ((symp_pair_vecP_add_smul_vecP ha hind u v α).mp hmem).2

theorem vecP_add_nevB_smul_vecP_mem_domain {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) {u v : ℂ} (hD : nevD a b ha hind u v = 0) :
    vecP a b ha hind u + nevB a b ha hind u v • vecP a b ha hind v ∈
      (jacobiClosure a b).domain :=
  (symp_pair_vecP_add_smul_vecP ha hind u v _).mpr ⟨hD, rfl⟩

private lemma symp_pair_vecQ_add_smul_vecQ {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (u v β : ℂ) :
    vecQ a b ha hind u + β • vecQ a b ha hind v ∈ (jacobiClosure a b).domain ↔
      nevA a b ha hind u v = 0 ∧ β = -nevC a b ha hind u v := by
  have hmem : vecQ a b ha hind u + β • vecQ a b ha hind v ∈ (jacobiClosure a b)†.domain :=
    (jacobiClosure a b)†.domain.add_mem (vecQ_mem_adjoint_domain ha hind u)
      ((jacobiClosure a b)†.domain.smul_mem β (vecQ_mem_adjoint_domain ha hind v))
  rw [mem_jacobiClosure_domain_iff_sympForm ha hind hmem]
  have hmk : (⟨vecQ a b ha hind u + β • vecQ a b ha hind v, hmem⟩ : (jacobiClosure a b)†.domain) =
      ⟨vecQ a b ha hind u, vecQ_mem_adjoint_domain ha hind u⟩ +
        β • ⟨vecQ a b ha hind v, vecQ_mem_adjoint_domain ha hind v⟩ := rfl
  rw [hmk, sympForm_add_right, sympForm_smul_right, sympForm_add_right, sympForm_smul_right,
    sympForm_vecQ_zero_vecQ, sympForm_vecQ_zero_vecQ,
    sympForm_vecP_zero_vecQ, sympForm_vecP_zero_vecQ]
  have hdet := nevA_mul_nevD_sub_nevB_mul_nevC a b ha hind 0 v
  rw [twoByTwo_elim_iff hdet]
  have h1 : -nevD a b ha hind 0 v * (nevA a b ha hind 0 u + β * nevA a b ha hind 0 v) +
      nevC a b ha hind 0 v * (nevB a b ha hind 0 u + β * nevB a b ha hind 0 v) =
      -(β + nevC a b ha hind u v) := by
    rw [nevC_comp a b ha hind u 0 v, nevA_swap a b ha hind 0 u, nevC_swap a b ha hind 0 u]
    linear_combination (norm := ring) -β * hdet
  have h2 : -nevB a b ha hind 0 v * (nevA a b ha hind 0 u + β * nevA a b ha hind 0 v) +
      nevA a b ha hind 0 v * (nevB a b ha hind 0 u + β * nevB a b ha hind 0 v) =
      -nevA a b ha hind u v := by
    rw [nevA_comp a b ha hind u 0 v, nevA_swap a b ha hind 0 u, nevC_swap a b ha hind 0 u]
    ring
  rw [h1, h2, neg_eq_zero, neg_eq_zero, add_eq_zero_iff_eq_neg, and_comm]

/-- **Theorem `thm:pqmain` (ii)** (`besz10.tex:175-176`): $\mathfrak{q}_u + \beta \mathfrak{q}_v
\in D(T)$ for some $\beta$ iff $A(u, v) = 0$, and then $\beta = -C(u, v)$ uniquely. -/
theorem vecQ_add_smul_vecQ_mem_domain_iff {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (u v : ℂ) :
    (∃ β : ℂ, vecQ a b ha hind u + β • vecQ a b ha hind v ∈ (jacobiClosure a b).domain) ↔
      nevA a b ha hind u v = 0 := by
  constructor
  · rintro ⟨β, hβ⟩
    exact ((symp_pair_vecQ_add_smul_vecQ ha hind u v β).mp hβ).1
  · intro hA
    exact ⟨-nevC a b ha hind u v, (symp_pair_vecQ_add_smul_vecQ ha hind u v _).mpr ⟨hA, rfl⟩⟩

theorem eq_neg_nevC_of_vecQ_add_smul_vecQ_mem_domain {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) {u v β : ℂ}
    (hmem : vecQ a b ha hind u + β • vecQ a b ha hind v ∈ (jacobiClosure a b).domain) :
    β = -nevC a b ha hind u v :=
  ((symp_pair_vecQ_add_smul_vecQ ha hind u v β).mp hmem).2

theorem vecQ_sub_nevC_smul_vecQ_mem_domain {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) {u v : ℂ} (hA : nevA a b ha hind u v = 0) :
    vecQ a b ha hind u - nevC a b ha hind u v • vecQ a b ha hind v ∈
      (jacobiClosure a b).domain := by
  rw [sub_eq_add_neg, ← neg_smul]
  exact (symp_pair_vecQ_add_smul_vecQ ha hind u v _).mpr ⟨hA, rfl⟩

private lemma symp_pair_vecP_add_smul_vecQ {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (u v γ : ℂ) :
    vecP a b ha hind u + γ • vecQ a b ha hind v ∈ (jacobiClosure a b).domain ↔
      nevB a b ha hind u v = 0 ∧ γ = -nevD a b ha hind u v := by
  have hmem : vecP a b ha hind u + γ • vecQ a b ha hind v ∈ (jacobiClosure a b)†.domain :=
    (jacobiClosure a b)†.domain.add_mem (vecP_mem_adjoint_domain ha hind u)
      ((jacobiClosure a b)†.domain.smul_mem γ (vecQ_mem_adjoint_domain ha hind v))
  rw [mem_jacobiClosure_domain_iff_sympForm ha hind hmem]
  have hmk : (⟨vecP a b ha hind u + γ • vecQ a b ha hind v, hmem⟩ : (jacobiClosure a b)†.domain) =
      ⟨vecP a b ha hind u, vecP_mem_adjoint_domain ha hind u⟩ +
        γ • ⟨vecQ a b ha hind v, vecQ_mem_adjoint_domain ha hind v⟩ := rfl
  rw [hmk, sympForm_add_right, sympForm_smul_right, sympForm_add_right, sympForm_smul_right,
    sympForm_vecQ_zero_vecP, sympForm_vecQ_zero_vecQ,
    sympForm_vecP_zero_vecP, sympForm_vecP_zero_vecQ]
  have hdet := nevA_mul_nevD_sub_nevB_mul_nevC a b ha hind 0 v
  rw [twoByTwo_elim_iff hdet]
  have h1 : -nevD a b ha hind 0 v * (nevC a b ha hind 0 u + γ * nevA a b ha hind 0 v) +
      nevC a b ha hind 0 v * (nevD a b ha hind 0 u + γ * nevB a b ha hind 0 v) =
      -(γ + nevD a b ha hind u v) := by
    rw [nevD_comp a b ha hind u 0 v, nevD_swap a b ha hind 0 u, nevB_swap a b ha hind 0 u]
    linear_combination (norm := ring) -γ * hdet
  have h2 : -nevB a b ha hind 0 v * (nevC a b ha hind 0 u + γ * nevA a b ha hind 0 v) +
      nevA a b ha hind 0 v * (nevD a b ha hind 0 u + γ * nevB a b ha hind 0 v) =
      -nevB a b ha hind u v := by
    rw [nevB_comp a b ha hind u 0 v, nevD_swap a b ha hind 0 u, nevB_swap a b ha hind 0 u]
    ring
  rw [h1, h2, neg_eq_zero, neg_eq_zero, add_eq_zero_iff_eq_neg, and_comm]

/-- **Theorem `thm:pqmain` (iii)** (`besz10.tex:177-178`): $\mathfrak{p}_u + \gamma \mathfrak{q}_v
\in D(T)$ for some $\gamma$ iff $B(u, v) = 0$, and then $\gamma = -D(u, v)$ uniquely. -/
theorem vecP_add_smul_vecQ_mem_domain_iff {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (u v : ℂ) :
    (∃ γ : ℂ, vecP a b ha hind u + γ • vecQ a b ha hind v ∈ (jacobiClosure a b).domain) ↔
      nevB a b ha hind u v = 0 := by
  constructor
  · rintro ⟨γ, hγ⟩
    exact ((symp_pair_vecP_add_smul_vecQ ha hind u v γ).mp hγ).1
  · intro hB
    exact ⟨-nevD a b ha hind u v, (symp_pair_vecP_add_smul_vecQ ha hind u v _).mpr ⟨hB, rfl⟩⟩

theorem eq_neg_nevD_of_vecP_add_smul_vecQ_mem_domain {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) {u v γ : ℂ}
    (hmem : vecP a b ha hind u + γ • vecQ a b ha hind v ∈ (jacobiClosure a b).domain) :
    γ = -nevD a b ha hind u v :=
  ((symp_pair_vecP_add_smul_vecQ ha hind u v γ).mp hmem).2

theorem vecP_sub_nevD_smul_vecQ_mem_domain {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) {u v : ℂ} (hB : nevB a b ha hind u v = 0) :
    vecP a b ha hind u - nevD a b ha hind u v • vecQ a b ha hind v ∈
      (jacobiClosure a b).domain := by
  rw [sub_eq_add_neg, ← neg_smul]
  exact (symp_pair_vecP_add_smul_vecQ ha hind u v _).mpr ⟨hB, rfl⟩

/-- **Theorem `thm:pqmain` (iii), diagonal part** (`besz10.tex:177-178`):
$\mathfrak{p}_u + \gamma \mathfrak{q}_u \notin D(T)$ for all $u, \gamma \in \mathbb{C}$. -/
theorem vecP_add_smul_vecQ_self_notMem_domain {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (u γ : ℂ) :
    vecP a b ha hind u + γ • vecQ a b ha hind u ∉ (jacobiClosure a b).domain := by
  intro hmem
  have hB := ((symp_pair_vecP_add_smul_vecQ ha hind u u γ).mp hmem).1
  rw [nevB_self] at hB
  exact neg_ne_zero.mpr one_ne_zero hB

/-! ### Concrete Domain Subspaces $P, Q, M$ and $P(v_0), Q(v_0), M(v_0)$ -/

lemma vecP_add_nevB_self (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (u : ℂ) :
    vecP a b ha hind u + nevB a b ha hind u u • vecP a b ha hind u = 0 := by
  simp

lemma vecQ_sub_nevC_self (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (u : ℂ) :
    vecQ a b ha hind u - nevC a b ha hind u u • vecQ a b ha hind u = 0 := by
  simp

/-- Subspace $P = \mathrm{span}\{\mathfrak{p}_u + B(u,v)\mathfrak{p}_v \mid u, v \in \mathbb{C},
D(u,v)=0, u \ne v\} \le D(T)$ (`besz10.tex:183`). -/
def subspaceP (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) :
    Submodule ℂ ℓ² :=
  Submodule.span ℂ {w : ℓ² | ∃ u v : ℂ, nevD a b ha hind u v = 0 ∧ u ≠ v ∧
    w = vecP a b ha hind u + nevB a b ha hind u v • vecP a b ha hind v}

/-- Subspace $Q = \mathrm{span}\{\mathfrak{q}_u - C(u,v)\mathfrak{q}_v \mid u, v \in \mathbb{C},
A(u,v)=0, u \ne v\} \le D(T)$ (`besz10.tex:184`). -/
def subspaceQ (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) :
    Submodule ℂ ℓ² :=
  Submodule.span ℂ {w : ℓ² | ∃ u v : ℂ, nevA a b ha hind u v = 0 ∧ u ≠ v ∧
    w = vecQ a b ha hind u - nevC a b ha hind u v • vecQ a b ha hind v}

/-- Subspace $M = \mathrm{span}\{\mathfrak{p}_u - D(u,v)\mathfrak{q}_v \mid u, v \in \mathbb{C},
B(u,v)=0\} \le D(T)$ (`besz10.tex:185`). -/
def subspaceM (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) :
    Submodule ℂ ℓ² :=
  Submodule.span ℂ {w : ℓ² | ∃ u v : ℂ, nevB a b ha hind u v = 0 ∧
    w = vecP a b ha hind u - nevD a b ha hind u v • vecQ a b ha hind v}

/-- Subspace $P(v_0) = \mathrm{span}\{\mathfrak{p}_u + B(u,v_0)\mathfrak{p}_{v_0} \mid
u \in \mathbb{R}, D(u,v_0)=0, u \ne v_0\} \le D(T)$ (`eq:P`, `besz10.tex:192`). -/
def subspaceP_at (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (v₀ : ℝ) :
    Submodule ℂ ℓ² :=
  Submodule.span ℂ {w : ℓ² | ∃ u : ℝ, nevD a b ha hind (u : ℂ) (v₀ : ℂ) = 0 ∧ u ≠ v₀ ∧
    w = vecP a b ha hind (u : ℂ) + nevB a b ha hind (u : ℂ) (v₀ : ℂ) • vecP a b ha hind (v₀ : ℂ)}

/-- Subspace $Q(v_0) = \mathrm{span}\{\mathfrak{q}_u - C(u,v_0)\mathfrak{q}_{v_0} \mid
u \in \mathbb{R}, A(u,v_0)=0, u \ne v_0\} \le D(T)$ (`eq:Q`, `besz10.tex:193`). -/
def subspaceQ_at (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (v₀ : ℝ) :
    Submodule ℂ ℓ² :=
  Submodule.span ℂ {w : ℓ² | ∃ u : ℝ, nevA a b ha hind (u : ℂ) (v₀ : ℂ) = 0 ∧ u ≠ v₀ ∧
    w = vecQ a b ha hind (u : ℂ) - nevC a b ha hind (u : ℂ) (v₀ : ℂ) • vecQ a b ha hind (v₀ : ℂ)}

/-- Subspace $M(v_0) = \mathrm{span}\{\mathfrak{p}_u - D(u,v_0)\mathfrak{q}_{v_0} \mid
u \in \mathbb{R}, B(u,v_0)=0\} \le D(T)$ (`eq:M`, `besz10.tex:194`). -/
def subspaceM_at (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (v₀ : ℝ) :
    Submodule ℂ ℓ² :=
  Submodule.span ℂ {w : ℓ² | ∃ u : ℝ, nevB a b ha hind (u : ℂ) (v₀ : ℂ) = 0 ∧
    w = vecP a b ha hind (u : ℂ) - nevD a b ha hind (u : ℂ) (v₀ : ℂ) • vecQ a b ha hind (v₀ : ℂ)}

lemma subspaceP_def (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) :
    subspaceP a b ha hind = Submodule.span ℂ {w : ℓ² | ∃ u v : ℂ, nevD a b ha hind u v = 0 ∧
      u ≠ v ∧ w = vecP a b ha hind u + nevB a b ha hind u v • vecP a b ha hind v} := by rfl

lemma subspaceQ_def (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) :
    subspaceQ a b ha hind = Submodule.span ℂ {w : ℓ² | ∃ u v : ℂ, nevA a b ha hind u v = 0 ∧
      u ≠ v ∧ w = vecQ a b ha hind u - nevC a b ha hind u v • vecQ a b ha hind v} := by rfl

lemma subspaceM_def (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) :
    subspaceM a b ha hind = Submodule.span ℂ {w : ℓ² | ∃ u v : ℂ, nevB a b ha hind u v = 0 ∧
      w = vecP a b ha hind u - nevD a b ha hind u v • vecQ a b ha hind v} := by rfl

lemma subspaceP_at_def (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (v₀ : ℝ) :
    subspaceP_at a b ha hind v₀ = Submodule.span ℂ {w : ℓ² | ∃ u : ℝ,
      nevD a b ha hind (u : ℂ) (v₀ : ℂ) = 0 ∧ u ≠ v₀ ∧
      w = vecP a b ha hind (u : ℂ) +
        nevB a b ha hind (u : ℂ) (v₀ : ℂ) • vecP a b ha hind (v₀ : ℂ)} := by rfl

lemma subspaceQ_at_def (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (v₀ : ℝ) :
    subspaceQ_at a b ha hind v₀ = Submodule.span ℂ {w : ℓ² | ∃ u : ℝ,
      nevA a b ha hind (u : ℂ) (v₀ : ℂ) = 0 ∧ u ≠ v₀ ∧
      w = vecQ a b ha hind (u : ℂ) -
        nevC a b ha hind (u : ℂ) (v₀ : ℂ) • vecQ a b ha hind (v₀ : ℂ)} := by rfl

lemma subspaceM_at_def (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (v₀ : ℝ) :
    subspaceM_at a b ha hind v₀ = Submodule.span ℂ {w : ℓ² | ∃ u : ℝ,
      nevB a b ha hind (u : ℂ) (v₀ : ℂ) = 0 ∧
      w = vecP a b ha hind (u : ℂ) -
        nevD a b ha hind (u : ℂ) (v₀ : ℂ) • vecQ a b ha hind (v₀ : ℂ)} := by rfl

theorem subspaceP_le_domain (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) :
    subspaceP a b ha hind ≤ (jacobiClosure a b).domain := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨_, _, hD, _, rfl⟩
  exact vecP_add_nevB_smul_vecP_mem_domain ha hind hD

theorem subspaceQ_le_domain (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) :
    subspaceQ a b ha hind ≤ (jacobiClosure a b).domain := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨_, _, hA, _, rfl⟩
  exact vecQ_sub_nevC_smul_vecQ_mem_domain ha hind hA

theorem subspaceM_le_domain (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) :
    subspaceM a b ha hind ≤ (jacobiClosure a b).domain := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨_, _, hB, rfl⟩
  exact vecP_sub_nevD_smul_vecQ_mem_domain ha hind hB

theorem subspaceP_at_le_subspaceP (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (v₀ : ℝ) :
    subspaceP_at a b ha hind v₀ ≤ subspaceP a b ha hind := by
  refine Submodule.span_mono ?_
  rintro _ ⟨u, hD, hne, rfl⟩
  exact ⟨(u : ℂ), (v₀ : ℂ), hD, by exact_mod_cast hne, rfl⟩

theorem subspaceQ_at_le_subspaceQ (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (v₀ : ℝ) :
    subspaceQ_at a b ha hind v₀ ≤ subspaceQ a b ha hind := by
  refine Submodule.span_mono ?_
  rintro _ ⟨u, hA, hne, rfl⟩
  exact ⟨(u : ℂ), (v₀ : ℂ), hA, by exact_mod_cast hne, rfl⟩

theorem subspaceM_at_le_subspaceM (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (v₀ : ℝ) :
    subspaceM_at a b ha hind v₀ ≤ subspaceM a b ha hind := by
  refine Submodule.span_mono ?_
  rintro _ ⟨u, hB, rfl⟩
  exact ⟨(u : ℂ), (v₀ : ℂ), hB, rfl⟩

theorem subspaceP_at_le_domain (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (v₀ : ℝ) :
    subspaceP_at a b ha hind v₀ ≤ (jacobiClosure a b).domain :=
  (subspaceP_at_le_subspaceP a b ha hind v₀).trans (subspaceP_le_domain a b ha hind)

theorem subspaceQ_at_le_domain (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (v₀ : ℝ) :
    subspaceQ_at a b ha hind v₀ ≤ (jacobiClosure a b).domain :=
  (subspaceQ_at_le_subspaceQ a b ha hind v₀).trans (subspaceQ_le_domain a b ha hind)

theorem subspaceM_at_le_domain (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (v₀ : ℝ) :
    subspaceM_at a b ha hind v₀ ≤ (jacobiClosure a b).domain :=
  (subspaceM_at_le_subspaceM a b ha hind v₀).trans (subspaceM_le_domain a b ha hind)

end Papers.arxiv_2510_04690

end
