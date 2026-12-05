module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juliana Silva Canella, Norai Romeu Rocco,
   "The Non-Abelian Tensor Square of Finite Metacyclic Groups", arXiv:2510.16178,
   https://arxiv.org/abs/2510.16178. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Presentation.PowerConjugate.Basic
public import Papers.arxiv_2510_16178.PolycyclicNu

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Rocco's Presentation Isomorphism for $\nu(H)$ and the Four-Generator Presentation of $\nu(G)$

This module completes the presentation isomorphism half of Theorem 3.4 (`Rocco.nu`, part `(i)`)
and Corollary 3.5 (`cor:poly:nu`) from Section 3 of Canella and Rocco (`arXiv:2510.16178`) under
standard Lean axioms:

- `pcNuMulEquivNu`: for any finite group $H = \langle \mathcal{S} \mid \mathcal{R} \rangle$
  with a power-conjugate generating sequence $(a_0, \dots, a_{\mathrm{len}-1})$ of exponent
  vector $m$, `PCNuGroup rels conjWord` is canonically isomorphic to $\nu(H)$.
- `metacyclicNuMulEquivNu`: specializing to $G = g(a, b; m, n, r, s)$ with generating sequence
  $(b, a)$, the 4-generator presentation
  $\langle a, b, a^\varphi, b^\varphi \mid \mathcal{R}, \mathcal{R}^\varphi, \mathcal{W} \rangle$
  (`MetacyclicNuGroup m n r s`) is canonically isomorphic to $\nu(G)$.

## Main declarations

- `Papers.arxiv_2510_16178.pcNuMulEquivNu`
- `Papers.arxiv_2510_16178.metacyclicNuMulEquivNu`

## Source correspondence

- Theorem 3.4 (, part `(i)`, lines 306–310): `pcNuMulEquivNu`.
- Corollary 3.5 (, lines 313–333): `metacyclicNuMulEquivNu`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_16178

private lemma presentedGroup_closure_range_of' {α : Type*} (rels : Set (FreeGroup α)) :
    Subgroup.closure (Set.range (PresentedGroup.of (rels := rels))) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  refine QuotientGroup.induction_on x fun w ↦ ?_
  change PresentedGroup.mk rels w ∈ Subgroup.closure (Set.range (PresentedGroup.of (rels := rels)))
  exact FreeGroup.induction_on w (by rw [map_one]; exact Subgroup.one_mem _)
    (fun a ↦ Subgroup.subset_closure ⟨a, rfl⟩)
    (fun _ ih ↦ by rw [map_inv]; exact Subgroup.inv_mem _ ih)
    (fun _ _ ih₁ ih₂ ↦ by rw [map_mul]; exact Subgroup.mul_mem _ ih₁ ih₂)

private lemma mem_normalizer_of_rconj_mem_of_pow {K : Type*} [Group K] {M : Subgroup K}
    {g : K} {n : ℕ} (hn : 0 < n) (hg_pow : g ^ n = 1)
    (hconj : ∀ m ∈ M, rconj m g ∈ M) : g ∈ Subgroup.normalizer M := by
  have hrconj_pow : ∀ t : ℕ, ∀ m ∈ M, rconj m (g ^ t) ∈ M := fun t ↦ by
    induction t with
    | zero => intro m hm; simpa using hm
    | succ t ih => intro m hm; rw [pow_succ, ← rconj_rconj]; exact hconj _ (ih m hm)
  have hinv : ∀ m ∈ M, rconj m g⁻¹ ∈ M := fun m hm ↦ by
    have hinv_eq : g⁻¹ = g ^ (n - 1) := by
      apply mul_left_cancel (a := g)
      rw [mul_inv_cancel, ← pow_succ', Nat.sub_add_cancel hn, hg_pow]
    rw [hinv_eq]
    exact hrconj_pow (n - 1) m hm
  rw [Subgroup.mem_normalizer_iff]
  intro m
  refine ⟨fun hm ↦ by simpa [rconj_def] using hinv m hm, fun hm ↦ ?_⟩
  simpa [rconj_def, mul_assoc] using hconj (g * m * g⁻¹) hm

private lemma central_comm_rcomm_of_comm {Q : Type*} [Group Q] {N₁ N₂ : Subgroup Q}
    (hcomm : ∀ x ∈ N₁, ∀ y ∈ N₂, Commute x y) {a : Q}
    (hnorm : ∀ x ∈ N₁, a * x * a⁻¹ ∈ N₁) {m : Q} (hm : m ∈ N₁) {y : Q} (hy : y ∈ N₂) :
    Commute m (rcomm a y) := by
  have hcm : Commute m y := hcomm m hm y hy
  have hcn : Commute (a * m * a⁻¹) y := hcomm _ (hnorm m hm) y hy
  rw [Commute, SemiconjBy, rcomm_def]
  calc m * (a⁻¹ * y⁻¹ * a * y)
      = a⁻¹ * ((a * m * a⁻¹) * y⁻¹) * a * y := by group
    _ = a⁻¹ * (y⁻¹ * (a * m * a⁻¹)) * a * y := by rw [hcn.inv_right.eq]
    _ = a⁻¹ * y⁻¹ * a * (m * y) := by group
    _ = a⁻¹ * y⁻¹ * a * (y * m) := by rw [hcm.eq]
    _ = (a⁻¹ * y⁻¹ * a * y) * m := by group

private lemma commute_rcomm_of_commute {Q : Type*} [Group Q] {a x y : Q}
    (h1 : Commute x y) (h2 : Commute (a * x * a⁻¹) y) : Commute x (rcomm a y) := by
  rw [Commute, SemiconjBy, rcomm_def]
  calc x * (a⁻¹ * y⁻¹ * a * y)
      = a⁻¹ * ((a * x * a⁻¹) * y⁻¹) * a * y := by group
    _ = a⁻¹ * (y⁻¹ * (a * x * a⁻¹)) * a * y := by rw [h2.inv_right.eq]
    _ = a⁻¹ * y⁻¹ * a * (x * y) := by group
    _ = a⁻¹ * y⁻¹ * a * (y * x) := by rw [h1.eq]
    _ = (a⁻¹ * y⁻¹ * a * y) * x := by group

private lemma normal_of_rconj_gens_of_finPow {Q : Type*} [Group Q]
    {M : Subgroup Q} {T : Set Q} (hM : M = Subgroup.closure T)
    {G₁ G₂ : Set Q} (hgen : Subgroup.closure (G₁ ∪ G₂) = ⊤)
    (hG₁ : ∀ g ∈ G₁, ∃ o : ℕ, 0 < o ∧ g ^ o = 1 ∧ ∀ t ∈ T, rconj t g ∈ M)
    (hG₂ : ∀ g ∈ G₂, ∀ t ∈ T, rconj t g = t) : M.Normal := by
  have normOf : ∀ (g : Q), (∀ t ∈ T, rconj t g ∈ M) → ∀ m ∈ M, rconj m g ∈ M :=
    fun g hg m hm ↦ by
      have hle : Subgroup.closure T ≤ M.comap (MulAut.conj g⁻¹).toMonoidHom := by
        rw [Subgroup.closure_le]
        intro t ht
        have ht' : g⁻¹ * t * g ∈ M := by simpa [rconj_def] using hg t ht
        simpa [Subgroup.mem_comap, MulAut.conj_apply] using ht'
      rw [hM] at hm
      simpa [rconj_def, Subgroup.mem_comap, MulAut.conj_apply] using hle hm
  rw [← Subgroup.normalizer_eq_top_iff, eq_top_iff, ← hgen, Subgroup.closure_le]
  rintro g (hg₁ | hg₂)
  · obtain ⟨o, ho, hgo, hg_conj⟩ := hG₁ g hg₁
    exact mem_normalizer_of_rconj_mem_of_pow ho hgo (normOf g hg_conj)
  · have hM_cent : M ≤ Subgroup.centralizer ({g} : Set Q) := by
      rw [hM, Subgroup.closure_le]
      intro t ht
      refine Subgroup.mem_centralizer_iff.mpr fun x hx ↦ ?_
      have hxg : x = g := hx
      rw [hxg]
      have hr := hG₂ g hg₂ t ht
      rw [rconj_def, mul_assoc, inv_mul_eq_iff_eq_mul] at hr
      exact hr.symm
    change g ∈ Subgroup.normalizer M
    rw [Subgroup.mem_normalizer_iff]
    intro m
    refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
    · have hc := Subgroup.mem_centralizer_iff.mp (hM_cent hm) g rfl
      simpa [hc, mul_assoc] using hm
    · have hc := Subgroup.mem_centralizer_iff.mp (hM_cent hm) g rfl
      have hcomm : g * m * g⁻¹ = m := by
        calc g * m * g⁻¹ = g⁻¹ * (g * (g * m * g⁻¹)) := by group
          _ = g⁻¹ * (g * m * g⁻¹ * g) := by rw [← hc]
          _ = m := by group
      rwa [hcomm] at hm

private lemma commute_generators_quot {G₀ S : Type*} [Group G₀] [Group S]
    (Mk : Subgroup G₀) [Mk.Normal] (j₁ j₂ : S →* G₀) {T : Set S}
    (hS : Subgroup.closure T = ⊤)
    (hgen : ∀ u ∈ T, ∀ v ∈ T, rcomm (j₁ u) (j₂ v) ∈ Mk) :
    ∀ u v : S, rcomm (j₁ u) (j₂ v) ∈ Mk := by
  let Q := G₀ ⧸ Mk
  let π : G₀ →* Q := QuotientGroup.mk' Mk
  let ψ₁ : S →* Q := π.comp j₁
  let ψ₂ : S →* Q := π.comp j₂
  have hcomm_gen : ∀ u ∈ T, ∀ v ∈ T, Commute (ψ₁ u) (ψ₂ v) := by
    intro u hu v hv
    have hr1 : rcomm (ψ₁ u) (ψ₂ v) = 1 := by
      change π (rcomm (j₁ u) (j₂ v)) = 1
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact hgen u hu v hv
    rw [Commute, SemiconjBy]
    calc ψ₁ u * ψ₂ v = ψ₂ v * ψ₁ u * rcomm (ψ₁ u) (ψ₂ v) := by rw [rcomm_def]; group
      _ = ψ₂ v * ψ₁ u := by rw [hr1, mul_one]
  have hcomm_left : ∀ u ∈ T, ∀ v : S, Commute (ψ₁ u) (ψ₂ v) := by
    intro u hu v
    let R₂ : Subgroup S :=
      { carrier := {w | Commute (ψ₁ u) (ψ₂ w)}
        one_mem' := by simp
        mul_mem' := fun {a b} ha hb ↦ by
          change Commute _ (ψ₂ (a * b)); rw [map_mul]; exact ha.mul_right hb
        inv_mem' := fun {a} ha ↦ by
          change Commute _ (ψ₂ a⁻¹); rw [map_inv]; exact ha.inv_right }
    have htopR₂ : R₂ = ⊤ := by
      rw [eq_top_iff, ← hS, Subgroup.closure_le]
      exact fun w hw ↦ hcomm_gen u hu w hw
    have hv : v ∈ R₂ := htopR₂ ▸ Subgroup.mem_top (G := S) v
    exact hv
  have hcomm_all : ∀ u v : S, Commute (ψ₁ u) (ψ₂ v) := by
    intro u v
    let R₁ : Subgroup S :=
      { carrier := {w | Commute (ψ₁ w) (ψ₂ v)}
        one_mem' := by simp
        mul_mem' := fun {a b} ha hb ↦ by
          change Commute (ψ₁ (a * b)) _; rw [map_mul]; exact ha.mul_left hb
        inv_mem' := fun {a} ha ↦ by
          change Commute (ψ₁ a⁻¹) _; rw [map_inv]; exact ha.inv_left }
    have htopR₁ : R₁ = ⊤ := by
      rw [eq_top_iff, ← hS, Subgroup.closure_le]
      exact fun w hw ↦ hcomm_left w hw v
    have hu : u ∈ R₁ := htopR₁ ▸ Subgroup.mem_top (G := S) u
    exact hu
  intro u v
  rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply]
  change rcomm (ψ₁ u) (ψ₂ v) = 1
  rw [rcomm_def]
  calc (ψ₁ u)⁻¹ * (ψ₂ v)⁻¹ * ψ₁ u * ψ₂ v
      = (ψ₁ u)⁻¹ * (ψ₂ v)⁻¹ * (ψ₁ u * ψ₂ v) := by group
    _ = (ψ₁ u)⁻¹ * (ψ₂ v)⁻¹ * (ψ₂ v * ψ₁ u) := by rw [(hcomm_all u v).eq]
    _ = 1 := by group

private lemma rcomm_closure_normal_and_mem {G₀ S : Type*} [Group G₀] [Group S]
    (j₁ j₂ : S →* G₀) (hG₀ : j₁.range ⊔ j₂.range = ⊤)
    {M₁ : Subgroup G₀} [M₁.Normal]
    {N : Subgroup S} {x₀ : S} {T_N : Set S}
    (hN_gen : N = Subgroup.closure T_N)
    (hS_gen : Subgroup.closure (insert x₀ T_N) = ⊤)
    {o : ℕ} (ho : 0 < o) (hx₀_pow : x₀ ^ o = 1)
    (hx₀_norm : ∀ u ∈ N, x₀ * u * x₀⁻¹ ∈ N)
    (hx₀_rconj : ∀ y ∈ T_N, rconj y x₀ ∈ N)
    (hN_comm : ∀ u ∈ N, ∀ v ∈ N, rcomm (j₁ u) (j₂ v) ∈ M₁)
    (hrel₁ : ∀ y ∈ T_N, ∀ z ∈ insert x₀ T_N,
      rconj (rcomm (j₁ x₀) (j₂ y)) (j₁ z) = rcomm (j₁ (rconj x₀ z)) (j₂ (rconj y z)))
    (hrel₂ : ∀ y ∈ T_N, ∀ z ∈ insert x₀ T_N,
      rconj (rcomm (j₁ x₀) (j₂ y)) (j₂ z) = rcomm (j₁ (rconj x₀ z)) (j₂ (rconj y z))) :
    let π₁ := QuotientGroup.mk' M₁
    let a₀ := π₁ (j₁ x₀)
    let AQ : Subgroup (G₀ ⧸ M₁) :=
      Subgroup.closure {w | ∃ y ∈ T_N, rcomm a₀ (π₁ (j₂ y)) = w}
    AQ.Normal ∧ (∀ v ∈ N, rcomm a₀ (π₁ (j₂ v)) ∈ AQ) := by
  intro π₁ a₀ AQ
  let φ₁ : S →* G₀ ⧸ M₁ := π₁.comp j₁
  let φ₂ : S →* G₀ ⧸ M₁ := π₁.comp j₂
  let b₀ : G₀ ⧸ M₁ := φ₂ x₀
  let N₁Q : Subgroup (G₀ ⧸ M₁) := N.map φ₁
  let N₂Q : Subgroup (G₀ ⧸ M₁) := N.map φ₂
  have hN₁N₂_comm : ∀ u ∈ N₁Q, ∀ v ∈ N₂Q, Commute u v := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    have hrcomm1 : rcomm (φ₁ u) (φ₂ v) = 1 := by
      change π₁ (rcomm (j₁ u) (j₂ v)) = 1
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact hN_comm u hu v hv
    rw [Commute, SemiconjBy]
    calc φ₁ u * φ₂ v = φ₂ v * φ₁ u * rcomm (φ₁ u) (φ₂ v) := by rw [rcomm_def]; group
      _ = φ₂ v * φ₁ u := by rw [hrcomm1, mul_one]
  have ha₀_norm : ∀ u ∈ N₁Q, a₀ * u * a₀⁻¹ ∈ N₁Q := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨x₀ * u * x₀⁻¹, hx₀_norm u hu, by simp [a₀, φ₁]⟩
  have hcomm_N₁_a₀ : ∀ u ∈ N₁Q, ∀ v ∈ N₂Q, Commute u (rcomm a₀ v) :=
    fun u hu v hv ↦ central_comm_rcomm_of_comm hN₁N₂_comm ha₀_norm hu hv
  have hN2_gen : N₂Q = Subgroup.closure (φ₂ '' T_N) := by
    change N.map φ₂ = Subgroup.closure (φ₂ '' T_N)
    rw [hN_gen, MonoidHom.map_closure]
  have hN_cent_A : N₁Q ⊔ N₂Q ≤ Subgroup.centralizer (AQ : Set (G₀ ⧸ M₁)) := by
    refine sup_le ?_ ?_
    · intro u hu
      rw [Subgroup.mem_centralizer_iff]; intro z hz
      have hle : AQ ≤ (Subgroup.centralizer {u} : Subgroup (G₀ ⧸ M₁)) := by
        rw [Subgroup.closure_le]; rintro _ ⟨y, hy, rfl⟩
        refine Subgroup.mem_centralizer_iff.mpr fun x hx ↦ ?_
        have hxu : x = u := hx
        rw [hxu]
        exact (hcomm_N₁_a₀ u hu (φ₂ y)
          ⟨y, hN_gen ▸ Subgroup.subset_closure hy, rfl⟩).eq
      exact (Subgroup.mem_centralizer_iff.mp (hle hz) u rfl).symm
    · rw [hN2_gen, Subgroup.closure_le]; rintro _ ⟨r, hr, rfl⟩
      change φ₂ r ∈ (Subgroup.centralizer (AQ : Set (G₀ ⧸ M₁)))
      rw [Subgroup.mem_centralizer_iff]; intro z hz
      have hle : AQ ≤ (Subgroup.centralizer {φ₂ r} : Subgroup (G₀ ⧸ M₁)) := by
        rw [Subgroup.closure_le]; rintro _ ⟨y, hy, rfl⟩
        refine Subgroup.mem_centralizer_iff.mpr fun _ hx ↦ ?_
        obtain rfl : _ = φ₂ r := hx
        have heq1 : rconj (rcomm a₀ (φ₂ y)) (φ₂ r) = rconj (rcomm a₀ (φ₂ y)) (φ₁ r) := by
          change π₁ (rconj (rcomm (j₁ x₀) (j₂ y)) (j₂ r)) =
            π₁ (rconj (rcomm (j₁ x₀) (j₂ y)) (j₁ r))
          rw [hrel₂ y hy r (Or.inr hr), hrel₁ y hy r (Or.inr hr)]
        have hfix : rconj (rcomm a₀ (φ₂ y)) (φ₁ r) = rcomm a₀ (φ₂ y) := by
          have hc := hcomm_N₁_a₀ (φ₁ r) ⟨r, hN_gen ▸ Subgroup.subset_closure hr, rfl⟩ (φ₂ y)
            ⟨y, hN_gen ▸ Subgroup.subset_closure hy, rfl⟩
          rw [rconj_def, mul_assoc, ← hc.eq, inv_mul_cancel_left]
        rw [hfix, rconj_def, mul_assoc, inv_mul_eq_iff_eq_mul] at heq1
        exact heq1.symm
      exact (Subgroup.mem_centralizer_iff.mp (hle hz) (φ₂ r) rfl).symm
  have hrcomm_A_mem : ∀ v ∈ N, rcomm a₀ (φ₂ v) ∈ AQ := by
    let P : Subgroup N :=
      { carrier := {w | rcomm a₀ (φ₂ w.1) ∈ AQ}
        one_mem' := by simp [AQ.one_mem]
        mul_mem' := fun {w₁ w₂} hw₁ hw₂ ↦ by
          change rcomm a₀ (φ₂ (w₁.1 * w₂.1)) ∈ AQ
          rw [map_mul, rcomm_mul_right]
          have hcent := Subgroup.mem_centralizer_iff.mp
            (hN_cent_A (Subgroup.mem_sup_right ⟨w₂.1, w₂.2, rfl⟩)) _ hw₁
          have hfix : rconj (rcomm a₀ (φ₂ w₁.1)) (φ₂ w₂.1) = rcomm a₀ (φ₂ w₁.1) := by
            rw [rconj_def, mul_assoc, hcent, inv_mul_cancel_left]
          rw [hfix]
          exact AQ.mul_mem hw₂ hw₁
        inv_mem' := fun {w} hw ↦ by
          change rcomm a₀ (φ₂ w.1⁻¹) ∈ AQ
          have h0 := rcomm_mul_right a₀ (φ₂ w.1⁻¹) (φ₂ w.1)
          rw [← map_mul, inv_mul_cancel, map_one, rcomm_one_right] at h0
          have hcent := Subgroup.mem_centralizer_iff.mp
            (hN_cent_A (Subgroup.mem_sup_right ⟨w.1, w.2, rfl⟩)) _ (AQ.inv_mem hw)
          have heq1 : rconj (rcomm a₀ (φ₂ w.1⁻¹)) (φ₂ w.1) = (rcomm a₀ (φ₂ w.1))⁻¹ :=
            eq_inv_of_mul_eq_one_right h0.symm
          have heq2 : rconj ((rcomm a₀ (φ₂ w.1))⁻¹) (φ₂ w.1)⁻¹ = (rcomm a₀ (φ₂ w.1))⁻¹ := by
            rw [rconj_def, inv_inv, ← hcent, mul_assoc, mul_inv_cancel, mul_one]
          have hres := congr_arg (fun z ↦ rconj z (φ₂ w.1)⁻¹) heq1
          rw [rconj_rconj, mul_inv_cancel, rconj_one_right, heq2] at hres
          rw [hres]
          exact AQ.inv_mem hw }
    have hle : Subgroup.closure T_N ≤ P.map N.subtype := by
      rw [Subgroup.closure_le]
      intro y hy
      exact ⟨⟨y, hN_gen ▸ Subgroup.subset_closure hy⟩, Subgroup.subset_closure ⟨y, hy, rfl⟩, rfl⟩
    intro v hv
    have hv' : v ∈ Subgroup.closure T_N := hN_gen ▸ hv
    obtain ⟨⟨v', hv'⟩, hv'_mem, hvv'⟩ := hle hv'
    exact hvv' ▸ hv'_mem
  have hQ_gen : Subgroup.closure (({a₀, b₀} : Set (G₀ ⧸ M₁)) ∪
      ((N₁Q : Set _) ∪ (N₂Q : Set _))) = ⊤ := by
    let C₀ := Subgroup.closure (({a₀, b₀} : Set (G₀ ⧸ M₁)) ∪ ((N₁Q : Set _) ∪ (N₂Q : Set _)))
    have h1 : ∀ s : S, φ₁ s ∈ C₀ := by
      have hle : Subgroup.closure (insert x₀ T_N) ≤ C₀.comap φ₁ := by
        rw [Subgroup.closure_le]
        rintro s (rfl | hs)
        · exact Subgroup.subset_closure (Or.inl (Or.inl rfl))
        · exact Subgroup.subset_closure
            (Or.inr (Or.inl ⟨s, hN_gen ▸ Subgroup.subset_closure hs, rfl⟩))
      rw [hS_gen] at hle
      exact fun s ↦ hle (Subgroup.mem_top s)
    have h2 : ∀ s : S, φ₂ s ∈ C₀ := by
      have hle : Subgroup.closure (insert x₀ T_N) ≤ C₀.comap φ₂ := by
        rw [Subgroup.closure_le]
        rintro s (rfl | hs)
        · exact Subgroup.subset_closure (Or.inl (Or.inr rfl))
        · exact Subgroup.subset_closure
            (Or.inr (Or.inr ⟨s, hN_gen ▸ Subgroup.subset_closure hs, rfl⟩))
      rw [hS_gen] at hle
      exact fun s ↦ hle (Subgroup.mem_top s)
    rw [eq_top_iff]
    intro q _
    refine QuotientGroup.induction_on q fun g ↦ ?_
    have hle : j₁.range ⊔ j₂.range ≤ C₀.comap π₁ :=
      sup_le (by rintro _ ⟨s, rfl⟩; exact h1 s) (by rintro _ ⟨s, rfl⟩; exact h2 s)
    rw [hG₀] at hle
    exact hle (Subgroup.mem_top g)
  refine ⟨normal_of_rconj_gens_of_finPow rfl hQ_gen ?_ ?_, hrcomm_A_mem⟩
  · rintro g (rfl | rfl)
    · refine ⟨o, ho, ?_, ?_⟩
      · rw [show a₀ ^ o = φ₁ (x₀ ^ o) from (map_pow φ₁ x₀ o).symm, hx₀_pow, map_one]
      · rintro _ ⟨y, hy, rfl⟩
        have heq : rconj (rcomm a₀ (π₁ (j₂ y))) a₀ = rcomm a₀ (φ₂ (rconj y x₀)) := by
          change π₁ (rconj (rcomm (j₁ x₀) (j₂ y)) (j₁ x₀)) = π₁ (rcomm (j₁ x₀) (j₂ (rconj y x₀)))
          rw [hrel₁ y hy x₀ (Or.inl rfl), rconj_self]
        rw [heq]
        exact hrcomm_A_mem _ (hx₀_rconj y hy)
    · refine ⟨o, ho, ?_, ?_⟩
      · rw [show b₀ ^ o = φ₂ (x₀ ^ o) from (map_pow φ₂ x₀ o).symm, hx₀_pow, map_one]
      · rintro _ ⟨y, hy, rfl⟩
        have heq : rconj (rcomm a₀ (π₁ (j₂ y))) b₀ = rcomm a₀ (φ₂ (rconj y x₀)) := by
          change π₁ (rconj (rcomm (j₁ x₀) (j₂ y)) (j₂ x₀)) = π₁ (rcomm (j₁ x₀) (j₂ (rconj y x₀)))
          rw [hrel₂ y hy x₀ (Or.inl rfl), rconj_self]
        rw [heq]
        exact hrcomm_A_mem _ (hx₀_rconj y hy)
  · intro g hg t ht
    have hg_sup : g ∈ N₁Q ⊔ N₂Q := by
      rcases hg with hg₁ | hg₂
      · exact Subgroup.mem_sup_left hg₁
      · exact Subgroup.mem_sup_right hg₂
    have hcent := Subgroup.mem_centralizer_iff.mp (hN_cent_A hg_sup) t (Subgroup.subset_closure ht)
    rw [rconj_def, mul_assoc, hcent, inv_mul_cancel_left]

private lemma quot_center_step {G₀ S : Type*} [Group G₀] [Group S]
    (j₁ j₂ : S →* G₀) (hG₀ : j₁.range ⊔ j₂.range = ⊤)
    {M₁ : Subgroup G₀} [M₁.Normal]
    {N : Subgroup S} {x₀ : S} {T_N : Set S}
    (hN_gen : N = Subgroup.closure T_N)
    (hS_gen : Subgroup.closure (insert x₀ T_N) = ⊤)
    (hx₀_norm : ∀ u ∈ N, x₀ * u * x₀⁻¹ ∈ N)
    (hN_comm : ∀ u ∈ N, ∀ v ∈ N, rcomm (j₁ u) (j₂ v) ∈ M₁)
    (AQ BQ' : Subgroup (G₀ ⧸ M₁)) [AQ.Normal] [BQ'.Normal]
    (hA_mem : ∀ v ∈ N, rcomm (QuotientGroup.mk' M₁ (j₁ x₀)) (QuotientGroup.mk' M₁ (j₂ v)) ∈ AQ)
    (hB_mem : ∀ u ∈ N, rcomm (QuotientGroup.mk' M₁ (j₂ x₀)) (QuotientGroup.mk' M₁ (j₁ u)) ∈ BQ')
    (hA_le : AQ ≤ (Subgroup.closure
      {z : G₀ | ∃ u ∈ insert x₀ T_N, ∃ v ∈ insert x₀ T_N, rcomm (j₁ u) (j₂ v) = z}).map
        (QuotientGroup.mk' M₁))
    (hB_le : BQ' ≤ (Subgroup.closure
      {z : G₀ | ∃ u ∈ insert x₀ T_N, ∃ v ∈ insert x₀ T_N, rcomm (j₁ u) (j₂ v) = z}).map
        (QuotientGroup.mk' M₁))
    (hM₁_le : M₁ ≤ Subgroup.closure
      {z : G₀ | ∃ u ∈ insert x₀ T_N, ∃ v ∈ insert x₀ T_N, rcomm (j₁ u) (j₂ v) = z})
    (hrel₁_diag : rconj (rcomm (j₁ x₀) (j₂ x₀)) (j₁ x₀) = rcomm (j₁ x₀) (j₂ x₀))
    (hrel₂_diag : rconj (rcomm (j₁ x₀) (j₂ x₀)) (j₂ x₀) = rcomm (j₁ x₀) (j₂ x₀)) :
    let Mk_sub : Subgroup G₀ := Subgroup.closure
      {z : G₀ | ∃ u ∈ insert x₀ T_N, ∃ v ∈ insert x₀ T_N, rcomm (j₁ u) (j₂ v) = z}
    Mk_sub.Normal ∧ (∀ u v : S, rcomm (j₁ u) (j₂ v) ∈ Mk_sub) := by
  intro Mk_sub
  let π₁ : G₀ →* G₀ ⧸ M₁ := QuotientGroup.mk' M₁
  let φ₁ : S →* G₀ ⧸ M₁ := π₁.comp j₁
  let φ₂ : S →* G₀ ⧸ M₁ := π₁.comp j₂
  let a₀ : G₀ ⧸ M₁ := φ₁ x₀
  let b₀ : G₀ ⧸ M₁ := φ₂ x₀
  let AB : Subgroup (G₀ ⧸ M₁) := AQ ⊔ BQ'
  have hAB_norm : AB.Normal := Subgroup.sup_normal AQ BQ'
  let π₂ : G₀ ⧸ M₁ →* (G₀ ⧸ M₁) ⧸ AB := QuotientGroup.mk' AB
  let w' : (G₀ ⧸ M₁) ⧸ AB := π₂ (rcomm a₀ b₀)
  have hw'_center : w' ∈ Subgroup.center (((G₀ ⧸ M₁) ⧸ AB)) := by
    have ha_N₂ : ∀ v ∈ N, Commute (π₂ a₀) (π₂ (φ₂ v)) := by
      intro v hv
      have hr : rcomm (π₂ a₀) (π₂ (φ₂ v)) = 1 := by
        rw [← map_rcomm, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
        exact Subgroup.mem_sup_left (hA_mem v hv)
      rw [Commute, SemiconjBy]
      calc π₂ a₀ * π₂ (φ₂ v)
          = π₂ (φ₂ v) * π₂ a₀ * rcomm (π₂ a₀) (π₂ (φ₂ v)) := by rw [rcomm_def]; group
        _ = π₂ (φ₂ v) * π₂ a₀ := by rw [hr, mul_one]
    have hb_N₁ : ∀ u ∈ N, Commute (π₂ (φ₁ u)) (π₂ b₀) := by
      intro u hu
      have hr : rcomm (π₂ (φ₁ u)) (π₂ b₀) = 1 := by
        rw [← rcomm_inv, ← map_rcomm, inv_eq_one, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
        exact Subgroup.mem_sup_right (hB_mem u hu)
      rw [Commute, SemiconjBy]
      calc π₂ (φ₁ u) * π₂ b₀
          = π₂ b₀ * π₂ (φ₁ u) * rcomm (π₂ (φ₁ u)) (π₂ b₀) := by rw [rcomm_def]; group
        _ = π₂ b₀ * π₂ (φ₁ u) := by rw [hr, mul_one]
    have hw'_a₀ : π₂ a₀ * w' = w' * π₂ a₀ := by
      have hc : rconj (rcomm a₀ b₀) a₀ = rcomm a₀ b₀ := by
        change π₁ (rconj (rcomm (j₁ x₀) (j₂ x₀)) (j₁ x₀)) = π₁ (rcomm (j₁ x₀) (j₂ x₀))
        rw [hrel₁_diag]
      have h2 := congrArg π₂ hc
      rw [map_rconj, map_rcomm, rconj_def, mul_assoc, inv_mul_eq_iff_eq_mul] at h2
      exact h2.symm
    have hw'_b₀ : π₂ b₀ * w' = w' * π₂ b₀ := by
      have hc : rconj (rcomm a₀ b₀) b₀ = rcomm a₀ b₀ := by
        change π₁ (rconj (rcomm (j₁ x₀) (j₂ x₀)) (j₂ x₀)) = π₁ (rcomm (j₁ x₀) (j₂ x₀))
        rw [hrel₂_diag]
      have h2 := congrArg π₂ hc
      rw [map_rconj, map_rcomm, rconj_def, mul_assoc, inv_mul_eq_iff_eq_mul] at h2
      exact h2.symm
    let C : Subgroup (((G₀ ⧸ M₁) ⧸ AB)) := Subgroup.centralizer {w'}
    have h1 : ∀ s : S, π₂ (φ₁ s) ∈ C := by
      have hle : Subgroup.closure (insert x₀ T_N) ≤ C.comap (π₂.comp φ₁) := by
        rw [Subgroup.closure_le]
        rintro s (rfl | hs)
        · exact Subgroup.mem_centralizer_iff.mpr fun _ h ↦ by cases h; exact hw'_a₀.symm
        · refine Subgroup.mem_centralizer_iff.mpr fun _ h ↦ by
            cases h
            have hsN : s ∈ N := hN_gen ▸ Subgroup.subset_closure hs
            have hc := commute_rcomm_of_commute (hb_N₁ s hsN)
              (by simpa [π₂, φ₁, a₀] using hb_N₁ (x₀ * s * x₀⁻¹) (hx₀_norm s hsN))
            have hcw : Commute (π₂ (φ₁ s)) (rcomm (π₂ (φ₁ x₀)) (π₂ b₀)) := hc
            simpa [w', a₀, map_rcomm] using hcw.symm.eq
      rw [hS_gen] at hle
      exact fun s ↦ hle (Subgroup.mem_top s)
    have h2 : ∀ s : S, π₂ (φ₂ s) ∈ C := by
      have hle : Subgroup.closure (insert x₀ T_N) ≤ C.comap (π₂.comp φ₂) := by
        rw [Subgroup.closure_le]
        rintro s (rfl | hs)
        · exact Subgroup.mem_centralizer_iff.mpr fun _ h ↦ by cases h; exact hw'_b₀.symm
        · refine Subgroup.mem_centralizer_iff.mpr fun _ h ↦ by
            cases h
            have hsN : s ∈ N := hN_gen ▸ Subgroup.subset_closure hs
            have hc := commute_rcomm_of_commute (ha_N₂ s hsN).symm
              (by simpa [π₂, φ₂, b₀] using (ha_N₂ (x₀ * s * x₀⁻¹) (hx₀_norm s hsN)).symm)
            have hc' : Commute (π₂ (φ₂ s)) (rcomm (π₂ b₀) (π₂ a₀))⁻¹ := hc.inv_right
            rw [rcomm_inv] at hc'
            exact hc'.symm.eq
      rw [hS_gen] at hle
      exact fun s ↦ hle (Subgroup.mem_top s)
    have htopC : C = ⊤ := by
      rw [eq_top_iff]
      intro q _
      refine QuotientGroup.induction_on q fun q₁ ↦ ?_
      refine QuotientGroup.induction_on q₁ fun g ↦ ?_
      have hle : j₁.range ⊔ j₂.range ≤ C.comap (π₂.comp π₁) :=
        sup_le (by rintro _ ⟨s, rfl⟩; exact h1 s) (by rintro _ ⟨s, rfl⟩; exact h2 s)
      rw [hG₀] at hle
      exact hle (Subgroup.mem_top g)
    rw [Subgroup.mem_center_iff]
    intro g
    exact (Subgroup.mem_centralizer_iff.mp (htopC ▸ Subgroup.mem_top (G := (G₀ ⧸ M₁) ⧸ AB) g)
      w' rfl).symm
  let Z' : Subgroup (((G₀ ⧸ M₁) ⧸ AB)) := Subgroup.zpowers w'
  have hZ'_norm : Z'.Normal := ⟨fun z hz g ↦ by
    obtain ⟨t, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
    have hcz := Subgroup.zpow_mem (Subgroup.center _) hw'_center t
    rw [Subgroup.mem_center_iff.mp hcz g, mul_inv_cancel_right]
    exact ⟨t, rfl⟩⟩
  let N₃ : Subgroup G₀ := Z'.comap (π₂.comp π₁)
  have hN₃_norm : N₃.Normal := hZ'_norm.comap (π₂.comp π₁)
  have hMk_eq_N₃ : Mk_sub = N₃ := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro _ ⟨u, hu, v, hv, rfl⟩
      change π₂ (π₁ (rcomm (j₁ u) (j₂ v))) ∈ Z'
      rcases hu with hu_eq | hu <;> rcases hv with hv_eq | hv
      · rw [hu_eq, hv_eq]; exact Subgroup.mem_zpowers w'
      · have hvN : v ∈ N := hN_gen ▸ Subgroup.subset_closure hv
        have heq1 : π₂ (π₁ (rcomm (j₁ u) (j₂ v))) = 1 := by
          rw [hu_eq]
          exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_sup_left (hA_mem v hvN))
        rw [heq1]; exact Z'.one_mem
      · have huN : u ∈ N := hN_gen ▸ Subgroup.subset_closure hu
        have heq1 : π₂ (π₁ (rcomm (j₁ u) (j₂ v))) = 1 := by
          rw [hv_eq, ← inv_eq_one, ← map_inv, ← map_inv, rcomm_inv]
          exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_sup_right (hB_mem u huN))
        rw [heq1]; exact Z'.one_mem
      · have huN : u ∈ N := hN_gen ▸ Subgroup.subset_closure hu
        have hvN : v ∈ N := hN_gen ▸ Subgroup.subset_closure hv
        have heq1 : π₁ (rcomm (j₁ u) (j₂ v)) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr (hN_comm u huN v hvN)
        rw [heq1, map_one]; exact Z'.one_mem
    · intro g hg
      obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp hg
      let z₀ : G₀ := rcomm (j₁ x₀) (j₂ x₀)
      have hz₀_mem : z₀ ∈ Mk_sub :=
        Subgroup.subset_closure ⟨x₀, Or.inl rfl, x₀, Or.inl rfl, rfl⟩
      have hdiff : π₁ (g * (z₀ ^ t)⁻¹) ∈ AB := by
        rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply]
        change π₂ (π₁ (g * (z₀ ^ t)⁻¹)) = 1
        rw [map_mul, map_inv, map_zpow]
        change (π₂.comp π₁) g * (π₂ (π₁ z₀) ^ t)⁻¹ = 1
        rw [← ht]
        exact mul_inv_cancel (w' ^ t)
      have hAB_le : AB ≤ Mk_sub.map π₁ := sup_le hA_le hB_le
      obtain ⟨u, hu, hu_eq⟩ := hAB_le hdiff
      have hker : u⁻¹ * (g * (z₀ ^ t)⁻¹) ∈ M₁ := by
        rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply]
        change π₁ (u⁻¹ * (g * (z₀ ^ t)⁻¹)) = 1
        rw [map_mul, map_inv, hu_eq, inv_mul_cancel]
      have hprod : g = u * (u⁻¹ * (g * (z₀ ^ t)⁻¹)) * z₀ ^ t := by group
      rw [hprod]
      exact Mk_sub.mul_mem (Mk_sub.mul_mem hu (hM₁_le hker)) (Mk_sub.zpow_mem hz₀_mem t)
  have hMk_norm : Mk_sub.Normal := hMk_eq_N₃ ▸ hN₃_norm
  refine ⟨hMk_norm, commute_generators_quot Mk_sub j₁ j₂ hS_gen fun u hu v hv ↦ ?_⟩
  exact Subgroup.subset_closure ⟨u, hu, v, hv, rfl⟩

private lemma rcomm_laws_of_normal_commutators {H K : Type*} [Group H] [Group K] {len : ℕ}
    (x : Fin len → H) (hgen : Subgroup.closure (Set.range x) = ⊤)
    (ι₁ ι₂ : H →* K)
    (hrel₁ : ∀ i j k : Fin len,
      rconj (rcomm (ι₁ (x i)) (ι₂ (x j))) (ι₁ (x k)) =
        rcomm (ι₁ (rconj (x i) (x k))) (ι₂ (rconj (x j) (x k))))
    (hrel₂ : ∀ i j k : Fin len,
      rconj (rcomm (ι₁ (x i)) (ι₂ (x j))) (ι₂ (x k)) =
        rcomm (ι₁ (rconj (x i) (x k))) (ι₂ (rconj (x j) (x k))))
    (U : Subgroup K)
    (hU_def : U = Subgroup.closure {z : K | ∃ i j : Fin len, rcomm (ι₁ (x i)) (ι₂ (x j)) = z})
    (hU_norm : ι₁.range ⊔ ι₂.range ≤ Subgroup.normalizer U)
    (hU_rcomm : ∀ g₁ g₂ : H, rcomm (ι₁ g₁) (ι₂ g₂) ∈ U) :
    (∀ g₁ g₂ g₃ : H,
      rconj (rcomm (ι₁ g₁) (ι₂ g₂)) (ι₁ g₃) =
        rcomm (ι₁ (rconj g₁ g₃)) (ι₂ (rconj g₂ g₃))) ∧
    (∀ g₁ g₂ g₃ : H,
      rconj (rcomm (ι₁ g₁) (ι₂ g₂)) (ι₂ g₃) =
        rcomm (ι₁ (rconj g₁ g₃)) (ι₂ (rconj g₂ g₃))) := by
  let K₀ : Subgroup K := ι₁.range ⊔ ι₂.range
  have hU_le_K₀ : U ≤ K₀ := by
    rw [hU_def, Subgroup.closure_le]; rintro _ ⟨i, j, rfl⟩
    have hi : ι₁ (x i) ∈ K₀ := Subgroup.mem_sup_left ⟨x i, rfl⟩
    have hj : ι₂ (x j) ∈ K₀ := Subgroup.mem_sup_right ⟨x j, rfl⟩
    exact K₀.mul_mem (K₀.mul_mem (K₀.mul_mem (K₀.inv_mem hi) (K₀.inv_mem hj)) hi) hj
  let U₀ : Subgroup K₀ := U.subgroupOf K₀
  have hU₀_norm : U₀.Normal :=
    (Subgroup.normal_subgroupOf_iff hU_le_K₀).mpr fun u ku hu hku ↦
      (Subgroup.mem_normalizer_iff.mp (hU_norm hku) u).mp hu
  let C : Subgroup K₀ := Subgroup.centralizer (U₀ : Set K₀)
  have hC_norm : C.Normal := ⟨fun c hc g ↦ by
    rw [Subgroup.mem_centralizer_iff]; intro u hu
    have hu' : g⁻¹ * u * g ∈ U₀ := by simpa [mul_assoc] using hU₀_norm.conj_mem u hu g⁻¹
    have hc' := Subgroup.mem_centralizer_iff.mp hc (g⁻¹ * u * g) hu'
    calc u * (g * c * g⁻¹)
        = g * ((g⁻¹ * u * g) * c) * g⁻¹ := by group
      _ = g * (c * (g⁻¹ * u * g)) * g⁻¹ := by rw [hc']
      _ = (g * c * g⁻¹) * u := by group⟩
  let ι₁₀ : H →* K₀ := ι₁.codRestrict K₀ fun g ↦ Subgroup.mem_sup_left ⟨g, rfl⟩
  let ι₂₀ : H →* K₀ := ι₂.codRestrict K₀ fun g ↦ Subgroup.mem_sup_right ⟨g, rfl⟩
  have hθ_mem : ∀ g : H, ι₁₀ g * (ι₂₀ g)⁻¹ ∈ C := by
    intro g
    let πC : K₀ →* K₀ ⧸ C := QuotientGroup.mk' C
    have hle : Subgroup.closure (Set.range x) ≤ (πC.comp ι₁₀).eqLocus (πC.comp ι₂₀) := by
      rw [Subgroup.closure_le]; rintro _ ⟨k, rfl⟩
      change πC (ι₁₀ (x k)) = πC (ι₂₀ (x k))
      apply eq_of_mul_inv_eq_one
      rw [← map_inv, ← map_mul, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      rw [Subgroup.mem_centralizer_iff]; intro u hu
      have hU_cent : U ≤ (Subgroup.centralizer {ι₁ (x k) * (ι₂ (x k))⁻¹} : Subgroup K) := by
        rw [hU_def, Subgroup.closure_le]; rintro _ ⟨i, j, rfl⟩
        refine Subgroup.mem_centralizer_iff.mpr fun y hy ↦ ?_
        have hy_eq : y = ι₁ (x k) * (ι₂ (x k))⁻¹ := hy
        rw [hy_eq]
        have hr := (hrel₁ i j k).trans (hrel₂ i j k).symm
        rw [rconj_def, rconj_def] at hr
        calc ι₁ (x k) * (ι₂ (x k))⁻¹ * rcomm (ι₁ (x i)) (ι₂ (x j))
            = ι₁ (x k) * ((ι₂ (x k))⁻¹ * rcomm (ι₁ (x i)) (ι₂ (x j)) * ι₂ (x k)) *
                (ι₂ (x k))⁻¹ := by group
          _ = ι₁ (x k) * ((ι₁ (x k))⁻¹ * rcomm (ι₁ (x i)) (ι₂ (x j)) * ι₁ (x k)) *
                (ι₂ (x k))⁻¹ := by rw [← hr]
          _ = rcomm (ι₁ (x i)) (ι₂ (x j)) * (ι₁ (x k) * (ι₂ (x k))⁻¹) := by group
      have huK := hU_cent (Subgroup.mem_subgroupOf.mp hu)
      rw [Subgroup.mem_centralizer_iff] at huK
      exact Subtype.ext (huK _ rfl).symm
    have heq1 : πC (ι₁₀ g) = πC (ι₂₀ g) := hle (hgen ▸ Subgroup.mem_top g)
    have h1 : πC (ι₁₀ g * (ι₂₀ g)⁻¹) = 1 := by
      rw [map_mul, map_inv, heq1, mul_inv_cancel]
    exact (QuotientGroup.eq_one_iff _).mp h1
  have hact_eq : ∀ {u : K}, u ∈ U → ∀ g : H, rconj u (ι₁ g) = rconj u (ι₂ g) := by
    intro u hu g
    have hc := Subgroup.mem_centralizer_iff.mp (hθ_mem g) ⟨u, hU_le_K₀ hu⟩
      (Subgroup.mem_subgroupOf.mpr hu)
    have hc' : u * (ι₁ g * (ι₂ g)⁻¹) = (ι₁ g * (ι₂ g)⁻¹) * u := congrArg Subtype.val hc
    calc rconj u (ι₁ g)
        = (ι₁ g)⁻¹ * u * ι₁ g := rfl
      _ = (ι₂ g)⁻¹ * ((ι₁ g * (ι₂ g)⁻¹)⁻¹ * (u * (ι₁ g * (ι₂ g)⁻¹))) * ι₂ g := by group
      _ = (ι₂ g)⁻¹ * ((ι₁ g * (ι₂ g)⁻¹)⁻¹ * ((ι₁ g * (ι₂ g)⁻¹) * u)) * ι₂ g := by rw [hc']
      _ = (ι₂ g)⁻¹ * u * ι₂ g := by group
  let φ : H → H → K := fun g₁ g₂ ↦ rcomm (ι₁ g₁) (ι₂ g₂)
  have hmul_left : ∀ g₁ g₂ h : H, φ (g₁ * g₂) h = rconj (φ g₁ h) (ι₁ g₂) * φ g₂ h :=
    fun g₁ g₂ h ↦ by simp only [φ, map_mul, rcomm_mul_left]
  have hmul_right : ∀ g h₁ h₂ : H, φ g (h₁ * h₂) = φ g h₂ * rconj (φ g h₁) (ι₁ h₂) :=
    fun g h₁ h₂ ↦ by
      simp only [φ, map_mul, rcomm_mul_right]
      rw [hact_eq (hU_rcomm g h₁) h₂]
  have hinv_left : ∀ g h : H, φ g⁻¹ h = (rconj (φ g h) (ι₁ g⁻¹))⁻¹ := fun g h ↦ by
    have h0 := hmul_left g g⁻¹ h
    rw [mul_inv_cancel] at h0
    have h1 : φ 1 h = 1 := by simp [φ]
    rw [h1] at h0
    exact eq_inv_of_mul_eq_one_right h0.symm
  have hinv_right : ∀ g h : H, φ g h⁻¹ = (rconj (φ g h) (ι₁ h⁻¹))⁻¹ := fun g h ↦ by
    have h0 := hmul_right g h h⁻¹
    rw [mul_inv_cancel] at h0
    have h1 : φ g 1 = 1 := by simp [φ]
    rw [h1] at h0
    exact eq_inv_of_mul_eq_one_left h0.symm
  have hgen_z : ∀ z : H,
      (∀ i j : Fin len, rconj (φ (x i) (x j)) (ι₁ z) = φ (rconj (x i) z) (rconj (x j) z)) →
      ∀ g₁ g₂ : H, rconj (φ g₁ g₂) (ι₁ z) = φ (rconj g₁ z) (rconj g₂ z) := by
    intro z hbase
    have hfixed_y : ∀ y : H,
        (∀ i : Fin len, rconj (φ (x i) y) (ι₁ z) = φ (rconj (x i) z) (rconj y z)) →
        ∀ g₁ : H, rconj (φ g₁ y) (ι₁ z) = φ (rconj g₁ z) (rconj y z) := by
      intro y hy
      let Px : Subgroup H :=
        { carrier := {g | rconj (φ g y) (ι₁ z) = φ (rconj g z) (rconj y z)}
          one_mem' := by simp [φ]
          mul_mem' := fun {a b} ha hb ↦ by
            change rconj (φ (a * b) y) (ι₁ z) = φ (rconj (a * b) z) (rconj y z)
            rw [hmul_left, rconj_mul_left, rconj_mul_left, hmul_left, ← hb]
            congr 1
            have hc : rconj (rconj (φ a y) (ι₁ b)) (ι₁ z) =
                rconj (rconj (φ a y) (ι₁ z)) (ι₁ (rconj b z)) := by
              rw [rconj_rconj, rconj_rconj, ← map_mul, ← map_mul]; congr 2
              rw [rconj_def]; group
            rw [hc, ha]
          inv_mem' := fun {a} ha ↦ by
            change rconj (φ a⁻¹ y) (ι₁ z) = φ (rconj a⁻¹ z) (rconj y z)
            rw [hinv_left, rconj_inv_left, rconj_inv_left, hinv_left]
            congr 1
            have hc : rconj (rconj (φ a y) (ι₁ a⁻¹)) (ι₁ z) =
                rconj (rconj (φ a y) (ι₁ z)) (ι₁ (rconj a z)⁻¹) := by
              rw [rconj_rconj, rconj_rconj, ← map_mul, ← map_mul]; congr 2
              rw [rconj_def]; group
            rw [hc, ha] }
      have htop : Px = ⊤ := by
        rw [eq_top_iff, ← hgen, Subgroup.closure_le]; rintro _ ⟨i, rfl⟩; exact hy i
      exact fun g₁ ↦ (htop ▸ Subgroup.mem_top g₁ : g₁ ∈ Px)
    let Py : Subgroup H :=
      { carrier := {y | ∀ g₁ : H, rconj (φ g₁ y) (ι₁ z) = φ (rconj g₁ z) (rconj y z)}
        one_mem' := fun g₁ ↦ by simp [φ]
        mul_mem' := fun {a b} ha hb g₁ ↦ by
          rw [hmul_right, rconj_mul_left, rconj_mul_left, hmul_right, ← hb g₁]
          congr 1
          have hc : rconj (rconj (φ g₁ a) (ι₁ b)) (ι₁ z) =
              rconj (rconj (φ g₁ a) (ι₁ z)) (ι₁ (rconj b z)) := by
            rw [rconj_rconj, rconj_rconj, ← map_mul, ← map_mul]; congr 2
            rw [rconj_def]; group
          rw [hc, ha g₁]
        inv_mem' := fun {a} ha g₁ ↦ by
          rw [hinv_right, rconj_inv_left, rconj_inv_left, hinv_right]
          congr 1
          have hc : rconj (rconj (φ g₁ a) (ι₁ a⁻¹)) (ι₁ z) =
              rconj (rconj (φ g₁ a) (ι₁ z)) (ι₁ (rconj a z)⁻¹) := by
            rw [rconj_rconj, rconj_rconj, ← map_mul, ← map_mul]; congr 2
            rw [rconj_def]; group
          rw [hc, ha g₁] }
    have htop : Py = ⊤ := by
      rw [eq_top_iff, ← hgen, Subgroup.closure_le]
      rintro _ ⟨j, rfl⟩; exact hfixed_y (x j) fun i ↦ hbase i j
    exact fun g₁ g₂ ↦ (htop ▸ Subgroup.mem_top g₂ : g₂ ∈ Py) g₁
  let Pz : Subgroup H :=
    { carrier := {z | ∀ g₁ g₂ : H, rconj (φ g₁ g₂) (ι₁ z) = φ (rconj g₁ z) (rconj g₂ z)}
      one_mem' := fun g₁ g₂ ↦ by simp
      mul_mem' := fun {z₁ z₂} hz₁ hz₂ g₁ g₂ ↦ by
        rw [map_mul, ← rconj_rconj, hz₁, hz₂, rconj_rconj, rconj_rconj]
      inv_mem' := fun {z} hz g₁ g₂ ↦ by
        have e := hz (rconj g₁ z⁻¹) (rconj g₂ z⁻¹)
        rw [rconj_rconj, inv_mul_cancel, rconj_one_right, rconj_rconj, inv_mul_cancel,
          rconj_one_right] at e
        rw [← e, map_inv, rconj_rconj, mul_inv_cancel, rconj_one_right] }
  have htopPz : Pz = ⊤ := by
    rw [eq_top_iff, ← hgen, Subgroup.closure_le]
    rintro _ ⟨k, rfl⟩; exact hgen_z (x k) fun i j ↦ hrel₁ i j k
  have hlaw₁ : ∀ g₁ g₂ g₃ : H, rconj (φ g₁ g₂) (ι₁ g₃) = φ (rconj g₁ g₃) (rconj g₂ g₃) :=
    fun g₁ g₂ g₃ ↦ (htopPz ▸ Subgroup.mem_top g₃ : g₃ ∈ Pz) g₁ g₂
  refine ⟨hlaw₁, fun g₁ g₂ g₃ ↦ ?_⟩
  exact (hact_eq (hU_rcomm g₁ g₂) g₃).symm.trans (hlaw₁ g₁ g₂ g₃)

private lemma nuGroup_rcomm_step {H K : Type*} [Group H] [Group K] {len : ℕ}
    (x : Fin len → H) (m : Fin len → ℕ) (hm : ∀ i, 0 < m i)
    (hpow : ∀ i : Fin len, x i ^ m i ∈ TauCeti.generatorSuffix x ((i : ℕ) + 1))
    (hconj : ∀ i j : Fin len, i < j →
      x i * x j * (x i)⁻¹ ∈ TauCeti.generatorSuffix x ((i : ℕ) + 1))
    (ι₁ ι₂ : H →* K)
    (hrel₁ : ∀ i j k : Fin len,
      rconj (rcomm (ι₁ (x i)) (ι₂ (x j))) (ι₁ (x k)) =
        rcomm (ι₁ (rconj (x i) (x k))) (ι₂ (rconj (x j) (x k))))
    (hrel₂ : ∀ i j k : Fin len,
      rconj (rcomm (ι₁ (x i)) (ι₂ (x j))) (ι₂ (x k)) =
        rcomm (ι₁ (rconj (x i) (x k))) (ι₂ (rconj (x j) (x k))))
    (M : ℕ → Subgroup K)
    (hM_def : ∀ t : ℕ, M t = Subgroup.closure
      {z : K | ∃ (i j : Fin len), t ≤ (i : ℕ) ∧ t ≤ (j : ℕ) ∧
        rcomm (ι₁ (x i)) (ι₂ (x j)) = z})
    (Ksub : ℕ → Subgroup K)
    (hKsub_def : ∀ t : ℕ, Ksub t =
      (TauCeti.generatorSuffix x t).map ι₁ ⊔ (TauCeti.generatorSuffix x t).map ι₂)
    (k : ℕ) (hk : k < len)
    (ih_norm : Ksub (k + 1) ≤ Subgroup.normalizer (M (k + 1)))
    (ih_rcomm : ∀ u ∈ TauCeti.generatorSuffix x (k + 1),
      ∀ v ∈ TauCeti.generatorSuffix x (k + 1), rcomm (ι₁ u) (ι₂ v) ∈ M (k + 1)) :
    Ksub k ≤ Subgroup.normalizer (M k) ∧
      (∀ u ∈ TauCeti.generatorSuffix x k,
        ∀ v ∈ TauCeti.generatorSuffix x k, rcomm (ι₁ u) (ι₂ v) ∈ M k) := by
  let i₀ : Fin len := ⟨k, hk⟩
  let N := TauCeti.generatorSuffix x (k + 1)
  let Sk := TauCeti.generatorSuffix x k
  have hFinN : Finite N :=
    PaperLib.GroupTheory.Presentation.finite_generatorSuffix_of_power_conjugate
      x m hm hpow hconj (k + 1)
  have hFinSk : Finite Sk :=
    PaperLib.GroupTheory.Presentation.finite_generatorSuffix_of_power_conjugate
      x m hm hpow hconj k
  have hnorm_x : x i₀ ∈ Subgroup.normalizer N :=
    TauCeti.mem_normalizer_generatorSuffix x (k + 1) fun j hj ↦ hconj i₀ j hj
  have hnorm_x_conj : ∀ {v : H}, v ∈ N →
      rconj v (x i₀) ∈ N ∧ rconj v (x i₀)⁻¹ ∈ N := fun {v} hv ↦
    ⟨by simpa [rconj_def] using
        (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ hnorm_x) v).mp hv,
     by simpa [rconj_def] using (Subgroup.mem_normalizer_iff.mp hnorm_x v).mp hv⟩
  have hMk1_le : M (k + 1) ≤ Ksub k := by
    rw [hM_def (k + 1), Subgroup.closure_le]; rintro _ ⟨i, j, hi, hj, rfl⟩
    have hi' : ι₁ (x i) ∈ Ksub k := by
      rw [hKsub_def k]
      exact Subgroup.mem_sup_left (Subgroup.mem_map_of_mem _
        (TauCeti.apply_mem_generatorSuffix x i (by omega)))
    have hj' : ι₂ (x j) ∈ Ksub k := by
      rw [hKsub_def k]
      exact Subgroup.mem_sup_right (Subgroup.mem_map_of_mem _
        (TauCeti.apply_mem_generatorSuffix x j (by omega)))
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
      (Subgroup.inv_mem _ hi') (Subgroup.inv_mem _ hj')) hi') hj'
  let x₀Sk : Sk := ⟨x i₀, TauCeti.apply_mem_generatorSuffix x i₀ le_rfl⟩
  have hx₀_ord : 0 < orderOf x₀Sk := orderOf_pos x₀Sk
  have hx₀_pow : (x i₀) ^ orderOf x₀Sk = 1 :=
    congrArg Subtype.val (pow_orderOf_eq_one x₀Sk)
  have hnorm_a₀ : ι₁ (x i₀) ∈ Subgroup.normalizer (M (k + 1)) := by
    refine mem_normalizer_of_rconj_mem_of_pow hx₀_ord
      (by rw [← map_pow, hx₀_pow, map_one]) fun z hz ↦ ?_
    have hle : Subgroup.closure {z : K | ∃ (i j : Fin len), k + 1 ≤ (i : ℕ) ∧ k + 1 ≤ (j : ℕ) ∧
        rcomm (ι₁ (x i)) (ι₂ (x j)) = z} ≤
        (M (k + 1)).comap (MulAut.conj (ι₁ (x i₀))⁻¹).toMonoidHom := by
      rw [Subgroup.closure_le]; rintro _ ⟨i, j, hi, hj, rfl⟩
      have hr : (ι₁ (x i₀))⁻¹ * rcomm (ι₁ (x i)) (ι₂ (x j)) * ι₁ (x i₀) ∈ M (k + 1) := by
        rw [← rconj_def, hrel₁ i j i₀]
        exact ih_rcomm _ (hnorm_x_conj (TauCeti.apply_mem_generatorSuffix x i hi)).1 _
          (hnorm_x_conj (TauCeti.apply_mem_generatorSuffix x j hj)).1
      refine Subgroup.mem_comap.mpr ?_
      change ((ι₁ (x i₀))⁻¹ * rcomm (ι₁ (x i)) (ι₂ (x j)) * (ι₁ (x i₀))⁻¹⁻¹) ∈ M (k + 1)
      simpa only [inv_inv] using hr
    rw [← hM_def (k + 1)] at hle
    simpa [rconj_def] using hle hz
  have hnorm_b₀ : ι₂ (x i₀) ∈ Subgroup.normalizer (M (k + 1)) := by
    refine mem_normalizer_of_rconj_mem_of_pow hx₀_ord
      (by rw [← map_pow, hx₀_pow, map_one]) fun z hz ↦ ?_
    have hle : Subgroup.closure {z : K | ∃ (i j : Fin len), k + 1 ≤ (i : ℕ) ∧ k + 1 ≤ (j : ℕ) ∧
        rcomm (ι₁ (x i)) (ι₂ (x j)) = z} ≤
        (M (k + 1)).comap (MulAut.conj (ι₂ (x i₀))⁻¹).toMonoidHom := by
      rw [Subgroup.closure_le]; rintro _ ⟨i, j, hi, hj, rfl⟩
      have hr : (ι₂ (x i₀))⁻¹ * rcomm (ι₁ (x i)) (ι₂ (x j)) * ι₂ (x i₀) ∈ M (k + 1) := by
        rw [← rconj_def, hrel₂ i j i₀]
        exact ih_rcomm _ (hnorm_x_conj (TauCeti.apply_mem_generatorSuffix x i hi)).1 _
          (hnorm_x_conj (TauCeti.apply_mem_generatorSuffix x j hj)).1
      refine Subgroup.mem_comap.mpr ?_
      change ((ι₂ (x i₀))⁻¹ * rcomm (ι₁ (x i)) (ι₂ (x j)) * (ι₂ (x i₀))⁻¹⁻¹) ∈ M (k + 1)
      simpa only [inv_inv] using hr
    rw [← hM_def (k + 1)] at hle
    simpa [rconj_def] using hle hz
  have hK_norm : Ksub k ≤ Subgroup.normalizer (M (k + 1)) := by
    have hSk :=
      PaperLib.GroupTheory.Presentation.generatorSuffix_eq_sup_zpowers x i₀
    rw [hKsub_def k]
    refine sup_le ?_ ?_
    · rw [show (TauCeti.generatorSuffix x k : Subgroup H) =
          N ⊔ Subgroup.zpowers (x i₀) from hSk, Subgroup.map_sup]
      refine sup_le (le_trans (by rw [hKsub_def (k + 1)]; exact le_sup_left) ih_norm) ?_
      rw [Subgroup.map_le_iff_le_comap, Subgroup.zpowers_le]
      exact hnorm_a₀
    · rw [show (TauCeti.generatorSuffix x k : Subgroup H) =
          N ⊔ Subgroup.zpowers (x i₀) from hSk, Subgroup.map_sup]
      refine sup_le (le_trans (by rw [hKsub_def (k + 1)]; exact le_sup_right) ih_norm) ?_
      rw [Subgroup.map_le_iff_le_comap, Subgroup.zpowers_le]
      exact hnorm_b₀
  let M₁ : Subgroup (Ksub k) := (M (k + 1)).subgroupOf (Ksub k)
  have hM₁_norm : M₁.Normal :=
    (Subgroup.normal_subgroupOf_iff hMk1_le).mpr fun m km hm hkm ↦
      (Subgroup.mem_normalizer_iff.mp (hK_norm hkm) m).mp hm
  let j₁ : Sk →* Ksub k :=
    (ι₁.comp Sk.subtype).codRestrict (Ksub k) fun g ↦ by
      rw [hKsub_def k]; exact Subgroup.mem_sup_left ⟨g.1, g.2, rfl⟩
  let j₂ : Sk →* Ksub k :=
    (ι₂.comp Sk.subtype).codRestrict (Ksub k) fun g ↦ by
      rw [hKsub_def k]; exact Subgroup.mem_sup_right ⟨g.1, g.2, rfl⟩
  have hG₀ : j₁.range ⊔ j₂.range = ⊤ := by
    rw [eq_top_iff]; rintro ⟨g, hg⟩ _
    have h1 : (TauCeti.generatorSuffix x k).map ι₁ ≤
        Subgroup.map (Ksub k).subtype (j₁.range ⊔ j₂.range) := by
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨j₁ ⟨u, hu⟩, Subgroup.mem_sup_left ⟨⟨u, hu⟩, rfl⟩, rfl⟩
    have h2 : (TauCeti.generatorSuffix x k).map ι₂ ≤
        Subgroup.map (Ksub k).subtype (j₁.range ⊔ j₂.range) := by
      rintro _ ⟨v, hv, rfl⟩
      exact ⟨j₂ ⟨v, hv⟩, Subgroup.mem_sup_right ⟨⟨v, hv⟩, rfl⟩, rfl⟩
    have hsup := sup_le h1 h2
    rw [← hKsub_def k] at hsup
    obtain ⟨g', hg', hgg'⟩ := hsup hg
    have heq : g' = ⟨g, hg⟩ := Subtype.ext hgg'
    exact heq ▸ hg'
  let Nsub : Subgroup Sk := N.subgroupOf Sk
  let T_N : Set Sk := {s : Sk | ∃ (r : Fin len), k + 1 ≤ (r : ℕ) ∧ x r = s.1}
  have hN_gen : Nsub = Subgroup.closure T_N := by
    apply le_antisymm
    · rintro ⟨g, hgSk⟩ hgN
      have hle : Subgroup.closure (x '' {i : Fin len | k + 1 ≤ (i : ℕ)}) ≤
          (Subgroup.closure T_N).map Sk.subtype := by
        rw [Subgroup.closure_le]
        rintro _ ⟨r, hr, rfl⟩
        exact ⟨⟨x r, TauCeti.apply_mem_generatorSuffix x r (Nat.le_of_succ_le hr)⟩,
          Subgroup.subset_closure ⟨r, hr, rfl⟩, rfl⟩
      rw [← TauCeti.generatorSuffix_def x (k + 1)] at hle
      obtain ⟨⟨g', hg'⟩, hg'_mem, hgg'⟩ := hle hgN
      have heq : (⟨g', hg'⟩ : Sk) = ⟨g, hgSk⟩ := Subtype.ext hgg'
      exact heq ▸ hg'_mem
    · rw [Subgroup.closure_le]
      rintro s ⟨r, hr, hrs⟩
      change s.1 ∈ N
      rw [← hrs]
      exact TauCeti.apply_mem_generatorSuffix x r hr
  have hS_gen : Subgroup.closure (insert x₀Sk T_N) = ⊤ := by
    rw [eq_top_iff]; rintro ⟨g, hgSk⟩ _
    have hle : Subgroup.closure (x '' {i : Fin len | k ≤ (i : ℕ)}) ≤
        (Subgroup.closure (insert x₀Sk T_N)).map Sk.subtype := by
      rw [Subgroup.closure_le]
      rintro _ ⟨r, hr, rfl⟩
      refine ⟨⟨x r, TauCeti.apply_mem_generatorSuffix x r hr⟩, Subgroup.subset_closure ?_, rfl⟩
      by_cases hrk : (r : ℕ) = k
      · left; apply Subtype.ext; change x r = x i₀
        rw [show r = i₀ from Fin.ext hrk]
      · right; exact ⟨r, Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hr (Ne.symm hrk)), rfl⟩
    rw [← TauCeti.generatorSuffix_def x k] at hle
    obtain ⟨⟨g', hg'⟩, hg'_mem, hgg'⟩ := hle hgSk
    have heq : (⟨g', hg'⟩ : Sk) = ⟨g, hgSk⟩ := Subtype.ext hgg'
    exact heq ▸ hg'_mem
  have hx₀_norm' : ∀ u ∈ Nsub, x₀Sk * u * x₀Sk⁻¹ ∈ Nsub := fun u hu ↦ by
    change x i₀ * u.1 * (x i₀)⁻¹ ∈ N
    exact (Subgroup.mem_normalizer_iff.mp hnorm_x u.1).mp hu
  have hx₀_rconj' : ∀ y ∈ T_N, rconj y x₀Sk ∈ Nsub := fun y ⟨r, hr, hrs⟩ ↦ by
    change rconj y.1 (x i₀) ∈ N
    rw [← hrs]
    exact (hnorm_x_conj (TauCeti.apply_mem_generatorSuffix x r hr)).1
  have hN_comm : ∀ u ∈ Nsub, ∀ v ∈ Nsub, rcomm (j₁ u) (j₂ v) ∈ M₁ := fun u hu v hv ↦
    Subgroup.mem_subgroupOf.mpr (ih_rcomm u.1 hu v.1 hv)
  have hj_idx : ∀ s ∈ insert x₀Sk T_N, ∃ r : Fin len, k ≤ (r : ℕ) ∧ s.1 = x r := by
    rintro s (rfl | ⟨r, hr, hrs⟩)
    · exact ⟨i₀, le_rfl, rfl⟩
    · exact ⟨r, Nat.le_trans (Nat.le_succ k) hr, hrs.symm⟩
  have hrel₁_Sk : ∀ a ∈ insert x₀Sk T_N, ∀ b ∈ insert x₀Sk T_N, ∀ z ∈ insert x₀Sk T_N,
      rconj (rcomm (j₁ a) (j₂ b)) (j₁ z) = rcomm (j₁ (rconj a z)) (j₂ (rconj b z)) := by
    intro a ha b hb z hz
    obtain ⟨ia, _, hia⟩ := hj_idx a ha
    obtain ⟨ib, _, hib⟩ := hj_idx b hb
    obtain ⟨iz, _, hiz⟩ := hj_idx z hz
    apply Subtype.ext
    change rconj (rcomm (ι₁ a.1) (ι₂ b.1)) (ι₁ z.1) =
      rcomm (ι₁ (rconj a.1 z.1)) (ι₂ (rconj b.1 z.1))
    rw [hia, hib, hiz]
    exact hrel₁ ia ib iz
  have hrel₂_Sk : ∀ a ∈ insert x₀Sk T_N, ∀ b ∈ insert x₀Sk T_N, ∀ z ∈ insert x₀Sk T_N,
      rconj (rcomm (j₁ a) (j₂ b)) (j₂ z) = rcomm (j₁ (rconj a z)) (j₂ (rconj b z)) := by
    intro a ha b hb z hz
    obtain ⟨ia, _, hia⟩ := hj_idx a ha
    obtain ⟨ib, _, hib⟩ := hj_idx b hb
    obtain ⟨iz, _, hiz⟩ := hj_idx z hz
    apply Subtype.ext
    change rconj (rcomm (ι₁ a.1) (ι₂ b.1)) (ι₂ z.1) =
      rcomm (ι₁ (rconj a.1 z.1)) (ι₂ (rconj b.1 z.1))
    rw [hia, hib, hiz]
    exact hrel₂ ia ib iz
  have hAQ := rcomm_closure_normal_and_mem j₁ j₂ hG₀ (M₁ := M₁) hN_gen hS_gen hx₀_ord
    (Subtype.ext hx₀_pow) hx₀_norm' hx₀_rconj' hN_comm
    (fun y hy z hz ↦ hrel₁_Sk x₀Sk (Or.inl rfl) y (Or.inr hy) z hz)
    (fun y hy z hz ↦ hrel₂_Sk x₀Sk (Or.inl rfl) y (Or.inr hy) z hz)
  have hBQ := rcomm_closure_normal_and_mem j₂ j₁ (sup_comm j₁.range j₂.range ▸ hG₀)
    (M₁ := M₁) hN_gen hS_gen hx₀_ord (Subtype.ext hx₀_pow) hx₀_norm' hx₀_rconj'
    (fun u hu v hv ↦ by
      rw [← rcomm_inv (j₁ v) (j₂ u)]; exact M₁.inv_mem (hN_comm v hv u hu))
    (fun y hy z hz ↦ by
      have h := congr_arg Inv.inv (hrel₂_Sk y (Or.inr hy) x₀Sk (Or.inl rfl) z hz)
      simpa [rcomm_inv, rconj_inv_left] using h)
    (fun y hy z hz ↦ by
      have h := congr_arg Inv.inv (hrel₁_Sk y (Or.inr hy) x₀Sk (Or.inl rfl) z hz)
      simpa [rcomm_inv, rconj_inv_left] using h)
  dsimp only at hAQ hBQ
  have hNormA : (Subgroup.closure {w | ∃ y ∈ T_N,
      rcomm (QuotientGroup.mk' M₁ (j₁ x₀Sk)) (QuotientGroup.mk' M₁ (j₂ y)) = w}).Normal :=
    hAQ.1
  have hNormB : (Subgroup.closure {w | ∃ y ∈ T_N,
      rcomm (QuotientGroup.mk' M₁ (j₂ x₀Sk)) (QuotientGroup.mk' M₁ (j₁ y)) = w}).Normal :=
    hBQ.1
  let Mk_sub : Subgroup (Ksub k) := Subgroup.closure
    {z : Ksub k | ∃ u ∈ insert x₀Sk T_N, ∃ v ∈ insert x₀Sk T_N, rcomm (j₁ u) (j₂ v) = z}
  have hA_le : Subgroup.closure {w | ∃ y ∈ T_N,
      rcomm (QuotientGroup.mk' M₁ (j₁ x₀Sk)) (QuotientGroup.mk' M₁ (j₂ y)) = w} ≤
      Mk_sub.map (QuotientGroup.mk' M₁) := by
    rw [Subgroup.closure_le]; rintro _ ⟨y, hy, rfl⟩
    exact ⟨rcomm (j₁ x₀Sk) (j₂ y), Subgroup.subset_closure ⟨x₀Sk, Or.inl rfl, y, Or.inr hy, rfl⟩,
      rfl⟩
  have hB_le : Subgroup.closure {w | ∃ y ∈ T_N,
      rcomm (QuotientGroup.mk' M₁ (j₂ x₀Sk)) (QuotientGroup.mk' M₁ (j₁ y)) = w} ≤
      Mk_sub.map (QuotientGroup.mk' M₁) := by
    rw [Subgroup.closure_le]; rintro _ ⟨y, hy, rfl⟩
    refine ⟨(rcomm (j₁ y) (j₂ x₀Sk))⁻¹, Mk_sub.inv_mem
      (Subgroup.subset_closure ⟨y, Or.inr hy, x₀Sk, Or.inl rfl, rfl⟩), ?_⟩
    rw [map_inv, map_rcomm, rcomm_inv]
  have hM₁_le : M₁ ≤ Mk_sub := by
    intro y hy
    have hy_mem : (y : K) ∈ M (k + 1) := Subgroup.mem_subgroupOf.mp hy
    have hle : M (k + 1) ≤ Mk_sub.map (Ksub k).subtype := by
      rw [hM_def (k + 1), Subgroup.closure_le]; rintro _ ⟨i, j, hi, hj, rfl⟩
      refine ⟨rcomm (j₁ ⟨x i, TauCeti.apply_mem_generatorSuffix x i (by omega)⟩)
        (j₂ ⟨x j, TauCeti.apply_mem_generatorSuffix x j (by omega)⟩),
        Subgroup.subset_closure ?_, rfl⟩
      exact ⟨⟨x i, TauCeti.apply_mem_generatorSuffix x i (by omega)⟩,
        Or.inr ⟨i, hi, rfl⟩,
        ⟨x j, TauCeti.apply_mem_generatorSuffix x j (by omega)⟩,
        Or.inr ⟨j, hj, rfl⟩, rfl⟩
    obtain ⟨y', hy', hyy'⟩ := hle hy_mem
    exact (Subtype.ext hyy') ▸ hy'
  have hstep := quot_center_step j₁ j₂ hG₀ hN_gen hS_gen hx₀_norm' hN_comm _ _
    hAQ.2 hBQ.2 hA_le hB_le hM₁_le
    (by simpa [rconj_self] using hrel₁_Sk x₀Sk (Or.inl rfl) x₀Sk (Or.inl rfl) x₀Sk (Or.inl rfl))
    (by simpa [rconj_self] using hrel₂_Sk x₀Sk (Or.inl rfl) x₀Sk (Or.inl rfl) x₀Sk (Or.inl rfl))
  dsimp only at hstep
  have hMk_eq_map : M k = Mk_sub.map (Ksub k).subtype := by
    apply le_antisymm
    · rw [hM_def k, Subgroup.closure_le]; rintro _ ⟨i, j, hi, hj, rfl⟩
      refine Subgroup.mem_map.mpr ⟨rcomm (j₁ ⟨x i, TauCeti.apply_mem_generatorSuffix x i hi⟩)
        (j₂ ⟨x j, TauCeti.apply_mem_generatorSuffix x j hj⟩), Subgroup.subset_closure ?_, rfl⟩
      refine ⟨⟨x i, TauCeti.apply_mem_generatorSuffix x i hi⟩, ?_,
        ⟨x j, TauCeti.apply_mem_generatorSuffix x j hj⟩, ?_, rfl⟩
      · by_cases hik : (i : ℕ) = k
        · left; apply Subtype.ext; change x i = x i₀
          have hik' : i = i₀ := Fin.ext hik; rw [hik']
        · right; exact ⟨i, by omega, rfl⟩
      · by_cases hjk : (j : ℕ) = k
        · left; apply Subtype.ext; change x j = x i₀
          have hjk' : j = i₀ := Fin.ext hjk; rw [hjk']
        · right; exact ⟨j, by omega, rfl⟩
    · rw [MonoidHom.map_closure, hM_def k, Subgroup.closure_le]
      rintro _ ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩
      obtain ⟨iu, hiu_ge, hiu⟩ := hj_idx u hu
      obtain ⟨iv, hiv_ge, hiv⟩ := hj_idx v hv
      change rcomm (ι₁ u.1) (ι₂ v.1) ∈ _
      rw [hiu, hiv]
      exact Subgroup.subset_closure ⟨iu, iv, hiu_ge, hiv_ge, rfl⟩
  have hMk_le_K : M k ≤ Ksub k := by rw [hMk_eq_map]; exact Subgroup.map_subtype_le Mk_sub
  have hKsub_norm : Ksub k ≤ Subgroup.normalizer (M k) := by
    intro w hw
    rw [Subgroup.mem_normalizer_iff]; intro z
    refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · have hz_sub : ⟨z, hMk_le_K hz⟩ ∈ Mk_sub := by
        rw [hMk_eq_map] at hz; obtain ⟨z', hz', hzz'⟩ := hz
        have heq : z' = ⟨z, hMk_le_K hz⟩ := Subtype.ext hzz'
        exact heq ▸ hz'
      have hz_conj := hstep.1.conj_mem ⟨z, hMk_le_K hz⟩ hz_sub ⟨w, hw⟩
      rw [hMk_eq_map]
      exact ⟨_, hz_conj, rfl⟩
    · have hwz : w * z * w⁻¹ ∈ M k := hz
      have hwz_sub : ⟨w * z * w⁻¹, hMk_le_K hwz⟩ ∈ Mk_sub := by
        rw [hMk_eq_map] at hwz; obtain ⟨z', hz', hzz'⟩ := hwz
        have heq : z' = ⟨w * z * w⁻¹, hMk_le_K hwz⟩ := Subtype.ext hzz'
        exact heq ▸ hz'
      have hz_conj := hstep.1.conj_mem ⟨w * z * w⁻¹, hMk_le_K hwz⟩ hwz_sub ⟨w, hw⟩⁻¹
      have hK_mem : z ∈ Ksub k := by
        have hinv : w⁻¹ * (w * z * w⁻¹) * w = z := by group
        rw [← hinv]
        exact Ksub k |>.mul_mem (Ksub k |>.mul_mem (Ksub k |>.inv_mem hw) (hMk_le_K hwz)) hw
      rw [hMk_eq_map]
      refine ⟨⟨z, hK_mem⟩, ?_, rfl⟩
      have hz_eq : ⟨z, hK_mem⟩ = (⟨w, hw⟩ : Ksub k)⁻¹ * ⟨w * z * w⁻¹, hMk_le_K hwz⟩ *
          (⟨w, hw⟩ : Ksub k)⁻¹⁻¹ := by
        apply Subtype.ext; change z = w⁻¹ * (w * z * w⁻¹) * w⁻¹⁻¹; group
      rw [hz_eq]
      exact hz_conj
  refine ⟨hKsub_norm, fun u hu v hv ↦ ?_⟩
  rw [hMk_eq_map]
  exact ⟨rcomm (j₁ ⟨u, hu⟩) (j₂ ⟨v, hv⟩), hstep.2 ⟨u, hu⟩ ⟨v, hv⟩, rfl⟩

private lemma nuGroup_rcomm_laws_of_powerConjugate {H K : Type*} [Group H] [Group K] {len : ℕ}
    (x : Fin len → H) (m : Fin len → ℕ) (hm : ∀ i, 0 < m i)
    (hgen : Subgroup.closure (Set.range x) = ⊤)
    (hpow : ∀ i : Fin len, x i ^ m i ∈ TauCeti.generatorSuffix x ((i : ℕ) + 1))
    (hconj : ∀ i j : Fin len, i < j →
      x i * x j * (x i)⁻¹ ∈ TauCeti.generatorSuffix x ((i : ℕ) + 1))
    (ι₁ ι₂ : H →* K)
    (hrel₁ : ∀ i j k : Fin len,
      rconj (rcomm (ι₁ (x i)) (ι₂ (x j))) (ι₁ (x k)) =
        rcomm (ι₁ (rconj (x i) (x k))) (ι₂ (rconj (x j) (x k))))
    (hrel₂ : ∀ i j k : Fin len,
      rconj (rcomm (ι₁ (x i)) (ι₂ (x j))) (ι₂ (x k)) =
        rcomm (ι₁ (rconj (x i) (x k))) (ι₂ (rconj (x j) (x k)))) :
    (∀ g₁ g₂ g₃ : H,
      rconj (rcomm (ι₁ g₁) (ι₂ g₂)) (ι₁ g₃) =
        rcomm (ι₁ (rconj g₁ g₃)) (ι₂ (rconj g₂ g₃))) ∧
    (∀ g₁ g₂ g₃ : H,
      rconj (rcomm (ι₁ g₁) (ι₂ g₂)) (ι₂ g₃) =
        rcomm (ι₁ (rconj g₁ g₃)) (ι₂ (rconj g₂ g₃))) := by
  let M (k : ℕ) : Subgroup K :=
    Subgroup.closure
      {z : K | ∃ (i j : Fin len), k ≤ (i : ℕ) ∧ k ≤ (j : ℕ) ∧
        rcomm (ι₁ (x i)) (ι₂ (x j)) = z}
  let Ksub (k : ℕ) : Subgroup K :=
    (TauCeti.generatorSuffix x k).map ι₁ ⊔ (TauCeti.generatorSuffix x k).map ι₂
  have hinv_step : ∀ d : ℕ, d ≤ len →
      (Ksub (len - d) ≤ Subgroup.normalizer (M (len - d))) ∧
      (∀ u ∈ TauCeti.generatorSuffix x (len - d),
        ∀ v ∈ TauCeti.generatorSuffix x (len - d), rcomm (ι₁ u) (ι₂ v) ∈ M (len - d)) := by
    intro d
    induction d with
    | zero =>
      intro _; simp only [Nat.sub_zero]
      have hbot : M len = ⊥ := by
        rw [eq_bot_iff, Subgroup.closure_le]
        rintro _ ⟨i, _, hi, _, rfl⟩; exact absurd hi (not_le_of_gt i.isLt)
      have hKbot : Ksub len = ⊥ := by simp [Ksub]
      rw [hbot, hKbot]
      refine ⟨bot_le, fun u hu v hv ↦ ?_⟩
      rw [TauCeti.generatorSuffix_self] at hu hv
      rw [Subgroup.mem_bot.mp hu, Subgroup.mem_bot.mp hv, map_one, rcomm_one_left]
      exact Subgroup.one_mem _
    | succ d ih =>
      intro hd
      have hk : len - (d + 1) < len := by omega
      have hsucc : len - (d + 1) + 1 = len - d := by omega
      have hsub_ih := ih (by omega)
      rw [← hsucc] at hsub_ih
      exact nuGroup_rcomm_step x m hm hpow hconj ι₁ ι₂ hrel₁ hrel₂ M (fun _ ↦ rfl)
        Ksub (fun _ ↦ rfl) (len - (d + 1)) hk hsub_ih.1 hsub_ih.2
  obtain ⟨hU_norm, hU_rcomm⟩ := hinv_step len le_rfl
  rw [Nat.sub_self] at hU_norm hU_rcomm
  have hK₀_eq : Ksub 0 = ι₁.range ⊔ ι₂.range := by
    simp [Ksub, TauCeti.generatorSuffix_zero, hgen, MonoidHom.range_eq_map]
  have hU_eq : M 0 =
      Subgroup.closure {z : K | ∃ i j : Fin len, rcomm (ι₁ (x i)) (ι₂ (x j)) = z} := by
    apply le_antisymm <;> rw [Subgroup.closure_le]
    · rintro _ ⟨i, j, _, _, rfl⟩
      exact Subgroup.subset_closure ⟨i, j, rfl⟩
    · rintro _ ⟨i, j, rfl⟩
      exact Subgroup.subset_closure ⟨i, j, Nat.zero_le _, Nat.zero_le _, rfl⟩
  refine rcomm_laws_of_normal_commutators x hgen ι₁ ι₂ hrel₁ hrel₂ (M 0) hU_eq
    (hK₀_eq ▸ hU_norm) (fun g₁ g₂ ↦ hU_rcomm g₁ (by
      rw [TauCeti.generatorSuffix_zero, hgen]; exact Subgroup.mem_top g₁) g₂ (by
      rw [TauCeti.generatorSuffix_zero, hgen]; exact Subgroup.mem_top g₂))

/-- **Rocco's presentation theorem** (`Rocco.nu`, part `(i)`): if `PresentedGroup rels` is a finite
solvable group with power-conjugate generating sequence `PresentedGroup.of` of exponent vector
`m`, then `PCNuGroup rels conjWord` is canonically isomorphic to $\nu(\mathrm{PresentedGroup}\;
\mathrm{rels})$. -/
def pcNuMulEquivNu {len : ℕ} (rels : Set (FreeGroup (Fin len)))
    (conjWord : Fin len → Fin len → FreeGroup (Fin len))
    (m : Fin len → ℕ) (hm : ∀ i, 0 < m i)
    (hpow : ∀ i : Fin len,
      (PresentedGroup.of i : PresentedGroup rels) ^ m i ∈
        TauCeti.generatorSuffix (PresentedGroup.of (rels := rels)) ((i : ℕ) + 1))
    (hconj : ∀ i j : Fin len, i < j →
      (PresentedGroup.of i : PresentedGroup rels) * PresentedGroup.of j *
        (PresentedGroup.of i)⁻¹ ∈
        TauCeti.generatorSuffix (PresentedGroup.of (rels := rels)) ((i : ℕ) + 1))
    (hconjWord : ∀ i k : Fin len,
      PresentedGroup.mk rels (conjWord i k) =
        rconj (PresentedGroup.of i) (PresentedGroup.of k)) :
    PCNuGroup rels conjWord ≃* NuGroup (PresentedGroup rels) := by
  let H := PresentedGroup rels
  let K := PCNuGroup rels conjWord
  let x : Fin len → H := PresentedGroup.of
  have hgen : Subgroup.closure (Set.range x) = ⊤ := presentedGroup_closure_range_of' rels
  let ι₁ : H →* K :=
    PresentedGroup.toGroup
      (f := fun i : Fin len ↦ (PresentedGroup.of (.inl i : Fin len ⊕ Fin len) : K)) fun r hr ↦ by
      have h0 : PresentedGroup.mk (pcNuRelSet rels conjWord) (FreeGroup.map Sum.inl r) = 1 :=
        PresentedGroup.one_of_mem (Or.inl ⟨r, hr, rfl⟩)
      have heq : FreeGroup.lift
          (fun i : Fin len ↦ (PresentedGroup.of (.inl i : Fin len ⊕ Fin len) : K)) r =
          PresentedGroup.mk (pcNuRelSet rels conjWord) (FreeGroup.map Sum.inl r) := by
        refine FreeGroup.induction_on r rfl (fun _ ↦ rfl)
          (fun _ ih ↦ by rw [map_inv, map_inv, map_inv, ih])
          (fun _ _ ih₁ ih₂ ↦ by rw [map_mul, map_mul, map_mul, ih₁, ih₂])
      exact heq.trans h0
  let ι₂ : H →* K :=
    PresentedGroup.toGroup
      (f := fun i : Fin len ↦ (PresentedGroup.of (.inr i : Fin len ⊕ Fin len) : K)) fun r hr ↦ by
      have h0 : PresentedGroup.mk (pcNuRelSet rels conjWord) (FreeGroup.map Sum.inr r) = 1 :=
        PresentedGroup.one_of_mem (Or.inr (Or.inl ⟨r, hr, rfl⟩))
      have heq : FreeGroup.lift
          (fun i : Fin len ↦ (PresentedGroup.of (.inr i : Fin len ⊕ Fin len) : K)) r =
          PresentedGroup.mk (pcNuRelSet rels conjWord) (FreeGroup.map Sum.inr r) := by
        refine FreeGroup.induction_on r rfl (fun _ ↦ rfl)
          (fun _ ih ↦ by rw [map_inv, map_inv, map_inv, ih])
          (fun _ _ ih₁ ih₂ ↦ by rw [map_mul, map_mul, map_mul, ih₁, ih₂])
      exact heq.trans h0
  have hcomp₁ : ∀ w : FreeGroup (Fin len),
      ι₁ (PresentedGroup.mk rels w) =
        PresentedGroup.mk (pcNuRelSet rels conjWord) (FreeGroup.map Sum.inl w) := by
    intro w
    refine FreeGroup.induction_on w rfl (fun i ↦ by
      change ι₁ (PresentedGroup.of i) =
        (PresentedGroup.of (.inl i : Fin len ⊕ Fin len) : K)
      exact PresentedGroup.toGroup.of _)
      (fun _ ih ↦ by
        rw [map_inv, map_inv, map_inv, map_inv]
        exact congrArg Inv.inv ih)
      (fun _ _ ih₁ ih₂ ↦ by
        rw [map_mul, map_mul, map_mul, map_mul]
        exact congrArg₂ Mul.mul ih₁ ih₂)
  have hcomp₂ : ∀ w : FreeGroup (Fin len),
      ι₂ (PresentedGroup.mk rels w) =
        PresentedGroup.mk (pcNuRelSet rels conjWord) (FreeGroup.map Sum.inr w) := by
    intro w
    refine FreeGroup.induction_on w rfl (fun i ↦ by
      change ι₂ (PresentedGroup.of i) =
        (PresentedGroup.of (.inr i : Fin len ⊕ Fin len) : K)
      exact PresentedGroup.toGroup.of _)
      (fun _ ih ↦ by
        rw [map_inv, map_inv, map_inv, map_inv]
        exact congrArg Inv.inv ih)
      (fun _ _ ih₁ ih₂ ↦ by
        rw [map_mul, map_mul, map_mul, map_mul]
        exact congrArg₂ Mul.mul ih₁ ih₂)
  have hrel₁ : ∀ i j k : Fin len,
      rconj (rcomm (ι₁ (x i)) (ι₂ (x j))) (ι₁ (x k)) =
        rcomm (ι₁ (rconj (x i) (x k))) (ι₂ (rconj (x j) (x k))) := by
    intro i j k
    have h0 : PresentedGroup.mk (pcNuRelSet rels conjWord)
        (rconj (rcomm (FreeGroup.of (.inl i)) (FreeGroup.of (.inr j))) (FreeGroup.of (.inl k)) *
          (rcomm (FreeGroup.map Sum.inl (conjWord i k))
            (FreeGroup.map Sum.inr (conjWord j k)))⁻¹) = 1 :=
      PresentedGroup.one_of_mem (Or.inr (Or.inr (Or.inl ⟨i, j, k, rfl⟩)))
    simp only [map_mul, map_inv, map_rconj, map_rcomm] at h0
    have h1 := eq_of_mul_inv_eq_one h0
    rw [← hconjWord i k, ← hconjWord j k, hcomp₁, hcomp₂]
    exact h1
  have hrel₂ : ∀ i j k : Fin len,
      rconj (rcomm (ι₁ (x i)) (ι₂ (x j))) (ι₂ (x k)) =
        rcomm (ι₁ (rconj (x i) (x k))) (ι₂ (rconj (x j) (x k))) := by
    intro i j k
    have h0 : PresentedGroup.mk (pcNuRelSet rels conjWord)
        (rconj (rcomm (FreeGroup.of (.inl i)) (FreeGroup.of (.inr j))) (FreeGroup.of (.inr k)) *
          (rcomm (FreeGroup.map Sum.inl (conjWord i k))
            (FreeGroup.map Sum.inr (conjWord j k)))⁻¹) = 1 :=
      PresentedGroup.one_of_mem (Or.inr (Or.inr (Or.inr ⟨i, j, k, rfl⟩)))
    simp only [map_mul, map_inv, map_rconj, map_rcomm] at h0
    have h1 := eq_of_mul_inv_eq_one h0
    rw [← hconjWord i k, ← hconjWord j k, hcomp₁, hcomp₂]
    exact h1
  obtain ⟨hlaw₁, hlaw₂⟩ := nuGroup_rcomm_laws_of_powerConjugate x m hm hgen hpow hconj ι₁ ι₂
    hrel₁ hrel₂
  let ψ : K →* NuGroup H := pcNuToNu rels conjWord hconjWord
  let τ : NuGroup H →* K := NuGroup.lift ι₁ ι₂ hlaw₁ hlaw₂
  have hleft : τ.comp ψ = MonoidHom.id K := by
    refine PresentedGroup.ext fun s ↦ ?_
    cases s with
    | inl i =>
      change τ (ψ (PresentedGroup.of (.inl i))) =
        (PresentedGroup.of (.inl i : Fin len ⊕ Fin len) : K)
      rw [pcNuToNu_of_inl, NuGroup.lift_inlHom]
      exact PresentedGroup.toGroup.of _
    | inr i =>
      change τ (ψ (PresentedGroup.of (.inr i))) =
        (PresentedGroup.of (.inr i : Fin len ⊕ Fin len) : K)
      rw [pcNuToNu_of_inr, NuGroup.lift_inrHom]
      exact PresentedGroup.toGroup.of _
  have hright : ψ.comp τ = MonoidHom.id (NuGroup H) := by
    refine NuGroup.hom_ext ?_ ?_
    · intro g
      have h1 : (ψ.comp τ).comp NuGroup.inlHom = NuGroup.inlHom := by
        refine PresentedGroup.ext fun i ↦ ?_
        change ψ (τ (NuGroup.inlHom (x i))) = NuGroup.inlHom (x i)
        rw [NuGroup.lift_inlHom]
        have hι : ι₁ (x i) = (PresentedGroup.of (.inl i : Fin len ⊕ Fin len) : K) :=
          PresentedGroup.toGroup.of _
        rw [hι]
        exact pcNuToNu_of_inl rels conjWord hconjWord i
      exact DFunLike.congr_fun h1 g
    · intro g
      have h2 : (ψ.comp τ).comp NuGroup.inrHom = NuGroup.inrHom := by
        refine PresentedGroup.ext fun i ↦ ?_
        change ψ (τ (NuGroup.inrHom (x i))) = NuGroup.inrHom (x i)
        rw [NuGroup.lift_inrHom]
        have hι : ι₂ (x i) = (PresentedGroup.of (.inr i : Fin len ⊕ Fin len) : K) :=
          PresentedGroup.toGroup.of _
        rw [hι]
        exact pcNuToNu_of_inr rels conjWord hconjWord i
      exact DFunLike.congr_fun h2 g
  exact MonoidHom.toMulEquiv ψ τ hleft hright

/-- For any finite metacyclic group $G = g(a, b; m, n, r, s)$ with $0 < m$ and $0 < n$, the
4-generator presented group
$\langle a, b, a^\varphi, b^\varphi \mid \mathcal{R}, \mathcal{R}^\varphi, \mathcal{W} \rangle$
(`MetacyclicNuGroup m n r s`) is canonically isomorphic to $\nu(G)$. -/
def metacyclicNuMulEquivNu {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n) :
    MetacyclicNuGroup m n r s ≃* NuGroup (MetacyclicGroup m n r s) := by
  let G := MetacyclicGroup m n r s
  let K := MetacyclicNuGroup m n r s
  let a : K := PresentedGroup.of (0 : Fin 4)
  let b : K := PresentedGroup.of (1 : Fin 4)
  let af : K := PresentedGroup.of (2 : Fin 4)
  let bf : K := PresentedGroup.of (3 : Fin 4)
  have hw_eq : ∀ {lhs rhs : FreeGroup (Fin 4)},
      lhs * rhs⁻¹ ∈ metacyclicNuRelSet m n r s →
      (PresentedGroup.mk (metacyclicNuRelSet m n r s) lhs : K) =
        (PresentedGroup.mk (metacyclicNuRelSet m n r s) rhs : K) := by
    intro lhs rhs hw
    have h : PresentedGroup.mk (metacyclicNuRelSet m n r s) (lhs * rhs⁻¹) = 1 :=
      PresentedGroup.one_of_mem hw
    rw [map_mul, map_inv] at h
    exact eq_of_mul_inv_eq_one h
  let fa : FreeGroup (Fin 4) := FreeGroup.of 0
  let fb : FreeGroup (Fin 4) := FreeGroup.of 1
  let faf : FreeGroup (Fin 4) := FreeGroup.of 2
  let fbf : FreeGroup (Fin 4) := FreeGroup.of 3
  have hmem0 : ∀ {w : FreeGroup (Fin 4)}, w ∈ ({fa ^ m, fb ^ n * (fa ^ s)⁻¹,
      rconj fa fb * (fa ^ r)⁻¹, faf ^ m, fbf ^ n * (faf ^ s)⁻¹, rconj faf fbf * (faf ^ r)⁻¹,
      rconj (rcomm fa faf) fa * (rcomm fa faf)⁻¹, rconj (rcomm fa faf) faf * (rcomm fa faf)⁻¹,
      rconj (rcomm fa faf) fb * (rcomm (rconj fa fb) (rconj faf fbf))⁻¹,
      rconj (rcomm fa faf) fbf * (rcomm (rconj fa fb) (rconj faf fbf))⁻¹,
      rconj (rcomm fa fbf) fa * (rcomm fa (rconj fbf faf))⁻¹,
      rconj (rcomm fa fbf) faf * (rcomm fa (rconj fbf faf))⁻¹,
      rconj (rcomm fa fbf) fb * (rcomm (rconj fa fb) fbf)⁻¹,
      rconj (rcomm fa fbf) fbf * (rcomm (rconj fa fb) fbf)⁻¹,
      rconj (rcomm fb faf) fa * (rcomm (rconj fb fa) faf)⁻¹,
      rconj (rcomm fb faf) faf * (rcomm (rconj fb fa) faf)⁻¹,
      rconj (rcomm fb faf) fb * (rcomm fb (rconj faf fbf))⁻¹,
      rconj (rcomm fb faf) fbf * (rcomm fb (rconj faf fbf))⁻¹,
      rconj (rcomm fb fbf) fa * (rcomm (rconj fb fa) (rconj fbf faf))⁻¹,
      rconj (rcomm fb fbf) faf * (rcomm (rconj fb fa) (rconj fbf faf))⁻¹,
      rconj (rcomm fb fbf) fb * (rcomm fb fbf)⁻¹,
      rconj (rcomm fb fbf) fbf * (rcomm fb fbf)⁻¹} : Set (FreeGroup (Fin 4))) →
      w ∈ metacyclicNuRelSet m n r s := by
    rw [metacyclicNuRelSet_def]; exact fun h ↦ h
  have ha_mk : (PresentedGroup.mk (metacyclicNuRelSet m n r s) fa : K) = a := rfl
  have hb_mk : (PresentedGroup.mk (metacyclicNuRelSet m n r s) fb : K) = b := rfl
  have haf_mk : (PresentedGroup.mk (metacyclicNuRelSet m n r s) faf : K) = af := rfl
  have hbf_mk : (PresentedGroup.mk (metacyclicNuRelSet m n r s) fbf : K) = bf := rfl
  have ha_pow : a ^ m = 1 := by
    have h := PresentedGroup.one_of_mem (hmem0 (Or.inl rfl))
    rw [map_pow] at h; exact h
  have hb_pow : b ^ n = a ^ s := by
    have h : (PresentedGroup.mk (metacyclicNuRelSet m n r s) (fb ^ n) : K) =
        PresentedGroup.mk (metacyclicNuRelSet m n r s) (fa ^ s) :=
      hw_eq (hmem0 (Or.inr (Or.inl rfl)))
    rw [map_pow, map_pow, ha_mk, hb_mk] at h
    exact h
  have ha_conj : b⁻¹ * a * b = a ^ r := by
    have h : (PresentedGroup.mk (metacyclicNuRelSet m n r s) (rconj fa fb) : K) =
        PresentedGroup.mk (metacyclicNuRelSet m n r s) (fa ^ r) :=
      hw_eq (hmem0 (Or.inr (Or.inr (Or.inl rfl))))
    rw [map_rconj, map_pow, rconj_def, ha_mk, hb_mk] at h
    exact h
  have haf_pow : af ^ m = 1 := by
    have h := PresentedGroup.one_of_mem (hmem0 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    rw [map_pow] at h; exact h
  have hbf_pow : bf ^ n = af ^ s := by
    have h : (PresentedGroup.mk (metacyclicNuRelSet m n r s) (fbf ^ n) : K) =
        PresentedGroup.mk (metacyclicNuRelSet m n r s) (faf ^ s) :=
      hw_eq (hmem0 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    rw [map_pow, map_pow, haf_mk, hbf_mk] at h
    exact h
  have haf_conj : bf⁻¹ * af * bf = af ^ r := by
    have h : (PresentedGroup.mk (metacyclicNuRelSet m n r s) (rconj faf fbf) : K) =
        PresentedGroup.mk (metacyclicNuRelSet m n r s) (faf ^ r) :=
      hw_eq (hmem0 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
    rw [map_rconj, map_pow, rconj_def, haf_mk, hbf_mk] at h
    exact h
  let ι₁ : G →* K := MetacyclicGroup.lift a b ha_pow hb_pow ha_conj
  let ι₂ : G →* K := MetacyclicGroup.lift af bf haf_pow hbf_pow haf_conj
  let x : Fin 2 → G := ![MetacyclicGroup.genB, MetacyclicGroup.genA]
  let seq : Fin 2 → ℕ := ![n, m]
  have hgen : Subgroup.closure (Set.range x) = ⊤ := by
    have hrange : Set.range x = ({MetacyclicGroup.genA, MetacyclicGroup.genB} : Set G) := by
      ext g
      simp only [Set.mem_range, Fin.exists_fin_two, x, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [hrange]
    exact metacyclicGroup_closure_genA_genB m n r s
  have hpow : ∀ i : Fin 2, x i ^ seq i ∈ TauCeti.generatorSuffix x ((i : ℕ) + 1) := by
    intro i; fin_cases i
    · dsimp [x, seq]; rw [MetacyclicGroup.genB_pow_n]
      exact Subgroup.pow_mem _
        (TauCeti.apply_mem_generatorSuffix x (1 : Fin 2) (by decide : 1 ≤ ((1 : Fin 2) : ℕ))) s
    · dsimp [x, seq]; rw [MetacyclicGroup.genA_pow_m, TauCeti.generatorSuffix_self]
      exact Subgroup.one_mem _
  have hbn_pow_inv : (MetacyclicGroup.genB : G) * MetacyclicGroup.genA * MetacyclicGroup.genB⁻¹ =
      MetacyclicGroup.genA ^ (r ^ (n - 1)) := by
    have hbn : (MetacyclicGroup.genB : G) ^ (n - 1) * MetacyclicGroup.genB =
        MetacyclicGroup.genA ^ s := by
      rw [← pow_succ, Nat.sub_add_cancel hn, MetacyclicGroup.genB_pow_n]
    have hb : (MetacyclicGroup.genB : G) =
        (MetacyclicGroup.genB ^ (n - 1))⁻¹ * MetacyclicGroup.genA ^ s :=
      eq_inv_mul_of_mul_eq hbn
    have hbinv : (MetacyclicGroup.genB : G)⁻¹ =
        (MetacyclicGroup.genA ^ s)⁻¹ * MetacyclicGroup.genB ^ (n - 1) := by
      nth_rw 1 [hb]; rw [mul_inv_rev, inv_inv]
    have hrconj_pow : ∀ k : ℕ,
        ((MetacyclicGroup.genB : G) ^ k)⁻¹ * MetacyclicGroup.genA * MetacyclicGroup.genB ^ k =
          MetacyclicGroup.genA ^ (r ^ k) := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        calc ((MetacyclicGroup.genB : G) ^ (k + 1))⁻¹ * MetacyclicGroup.genA *
              MetacyclicGroup.genB ^ (k + 1)
          _ = MetacyclicGroup.genB⁻¹ * (((MetacyclicGroup.genB : G) ^ k)⁻¹ *
                MetacyclicGroup.genA * MetacyclicGroup.genB ^ k) * MetacyclicGroup.genB := by
              rw [pow_succ', mul_inv_rev]; group
          _ = MetacyclicGroup.genB⁻¹ * (MetacyclicGroup.genA ^ (r ^ k)) *
                MetacyclicGroup.genB := by rw [ih]
          _ = (MetacyclicGroup.genB⁻¹ * MetacyclicGroup.genA * MetacyclicGroup.genB) ^ (r ^ k) := by
              have hcp := conj_pow (i := r ^ k)
                (a := (MetacyclicGroup.genB : G)⁻¹) (b := (MetacyclicGroup.genA : G))
              rw [inv_inv] at hcp; exact hcp.symm
          _ = MetacyclicGroup.genA ^ (r ^ (k + 1)) := by
              rw [MetacyclicGroup.conj_genA_genB, ← pow_mul, mul_comm, ← pow_succ]
    calc (MetacyclicGroup.genB : G) * MetacyclicGroup.genA * MetacyclicGroup.genB⁻¹
      _ = ((MetacyclicGroup.genB ^ (n - 1))⁻¹ * MetacyclicGroup.genA ^ s) *
            MetacyclicGroup.genA *
            ((MetacyclicGroup.genA ^ s)⁻¹ * MetacyclicGroup.genB ^ (n - 1)) := by
          nth_rw 1 [hb]; rw [hbinv]
      _ = ((MetacyclicGroup.genB : G) ^ (n - 1))⁻¹ *
            (MetacyclicGroup.genA ^ s * MetacyclicGroup.genA * (MetacyclicGroup.genA ^ s)⁻¹) *
            MetacyclicGroup.genB ^ (n - 1) := by group
      _ = ((MetacyclicGroup.genB : G) ^ (n - 1))⁻¹ * MetacyclicGroup.genA *
            MetacyclicGroup.genB ^ (n - 1) := by
          rw [(Commute.pow_self (MetacyclicGroup.genA : G) s).eq, mul_assoc,
            mul_inv_cancel_right, ← mul_assoc]
      _ = MetacyclicGroup.genA ^ (r ^ (n - 1)) := hrconj_pow (n - 1)
  have hconj : ∀ i j : Fin 2, i < j →
      x i * x j * (x i)⁻¹ ∈ TauCeti.generatorSuffix x ((i : ℕ) + 1) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one,
      lt_self_iff_false, not_lt_of_gt Fin.zero_lt_one] at hij
    dsimp [x]; rw [hbn_pow_inv]
    exact Subgroup.pow_mem _
      (TauCeti.apply_mem_generatorSuffix x (1 : Fin 2) (by decide : 1 ≤ ((1 : Fin 2) : ℕ)))
      (r ^ (n - 1))
  have hι₁a : ι₁ MetacyclicGroup.genA = a := MetacyclicGroup.lift_genA ..
  have hι₁b : ι₁ MetacyclicGroup.genB = b := MetacyclicGroup.lift_genB ..
  have hι₂a : ι₂ MetacyclicGroup.genA = af := MetacyclicGroup.lift_genA ..
  have hι₂b : ι₂ MetacyclicGroup.genB = bf := MetacyclicGroup.lift_genB ..
  have hrel_step : ∀ {lhs rhs : FreeGroup (Fin 4)},
      lhs * rhs⁻¹ ∈ metacyclicNuRelSet m n r s →
      (PresentedGroup.mk (metacyclicNuRelSet m n r s) lhs : K) =
        (PresentedGroup.mk (metacyclicNuRelSet m n r s) rhs : K) :=
    fun h ↦ hw_eq h
  have hx0 : x (0 : Fin 2) = MetacyclicGroup.genB := rfl
  have hx1 : x (1 : Fin 2) = MetacyclicGroup.genA := rfl
  have hrel₁ : ∀ i j k : Fin 2,
      rconj (rcomm (ι₁ (x i)) (ι₂ (x j))) (ι₁ (x k)) =
        rcomm (ι₁ (rconj (x i) (x k))) (ι₂ (rconj (x j) (x k))) := by
    intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, hx0, hx1,
        map_rconj, rconj_self, hι₁a, hι₁b, hι₂a, hι₂b]
    · have h := hrel_step (lhs := rconj (rcomm fb fbf) fb) (rhs := rcomm fb fbf)
        (hmem0 (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true]))
      simp only [map_rconj, map_rcomm, hb_mk, hbf_mk] at h; exact h
    · have h := hrel_step (lhs := rconj (rcomm fb fbf) fa)
        (rhs := rcomm (rconj fb fa) (rconj fbf faf))
        (hmem0 (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true]))
      simp only [map_rconj, map_rcomm, ha_mk, hb_mk, haf_mk, hbf_mk] at h; exact h
    · have h := hrel_step (lhs := rconj (rcomm fb faf) fb) (rhs := rcomm fb (rconj faf fbf))
        (hmem0 (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true]))
      simp only [map_rconj, map_rcomm, hb_mk, haf_mk, hbf_mk] at h; exact h
    · have h := hrel_step (lhs := rconj (rcomm fb faf) fa) (rhs := rcomm (rconj fb fa) faf)
        (hmem0 (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true]))
      simp only [map_rconj, map_rcomm, ha_mk, hb_mk, haf_mk] at h; exact h
    · have h := hrel_step (lhs := rconj (rcomm fa fbf) fb) (rhs := rcomm (rconj fa fb) fbf)
        (hmem0 (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true]))
      simp only [map_rconj, map_rcomm, ha_mk, hb_mk, hbf_mk] at h; exact h
    · have h := hrel_step (lhs := rconj (rcomm fa fbf) fa) (rhs := rcomm fa (rconj fbf faf))
        (hmem0 (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true]))
      simp only [map_rconj, map_rcomm, ha_mk, haf_mk, hbf_mk] at h; exact h
    · have h := hrel_step (lhs := rconj (rcomm fa faf) fb)
        (rhs := rcomm (rconj fa fb) (rconj faf fbf))
        (hmem0 (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true]))
      simp only [map_rconj, map_rcomm, ha_mk, hb_mk, haf_mk, hbf_mk] at h; exact h
    · have h := hrel_step (lhs := rconj (rcomm fa faf) fa) (rhs := rcomm fa faf)
        (hmem0 (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true]))
      simp only [map_rconj, map_rcomm, ha_mk, haf_mk] at h; exact h
  have hrel₂ : ∀ i j k : Fin 2,
      rconj (rcomm (ι₁ (x i)) (ι₂ (x j))) (ι₂ (x k)) =
        rcomm (ι₁ (rconj (x i) (x k))) (ι₂ (rconj (x j) (x k))) := by
    intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, hx0, hx1,
        map_rconj, rconj_self, hι₁a, hι₁b, hι₂a, hι₂b]
    · have h := hrel_step (lhs := rconj (rcomm fb fbf) fbf) (rhs := rcomm fb fbf)
        (hmem0 (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_true]))
      simp only [map_rconj, map_rcomm, hb_mk, hbf_mk] at h; exact h
    · have h := hrel_step (lhs := rconj (rcomm fb fbf) faf)
        (rhs := rcomm (rconj fb fa) (rconj fbf faf))
        (hmem0 (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true]))
      simp only [map_rconj, map_rcomm, ha_mk, hb_mk, haf_mk, hbf_mk] at h; exact h
    · have h := hrel_step (lhs := rconj (rcomm fb faf) fbf) (rhs := rcomm fb (rconj faf fbf))
        (hmem0 (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true]))
      simp only [map_rconj, map_rcomm, hb_mk, haf_mk, hbf_mk] at h; exact h
    · have h := hrel_step (lhs := rconj (rcomm fb faf) faf) (rhs := rcomm (rconj fb fa) faf)
        (hmem0 (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true]))
      simp only [map_rconj, map_rcomm, ha_mk, hb_mk, haf_mk] at h; exact h
    · have h := hrel_step (lhs := rconj (rcomm fa fbf) fbf) (rhs := rcomm (rconj fa fb) fbf)
        (hmem0 (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true]))
      simp only [map_rconj, map_rcomm, ha_mk, hb_mk, hbf_mk] at h; exact h
    · have h := hrel_step (lhs := rconj (rcomm fa fbf) faf) (rhs := rcomm fa (rconj fbf faf))
        (hmem0 (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true]))
      simp only [map_rconj, map_rcomm, ha_mk, haf_mk, hbf_mk] at h; exact h
    · have h := hrel_step (lhs := rconj (rcomm fa faf) fbf)
        (rhs := rcomm (rconj fa fb) (rconj faf fbf))
        (hmem0 (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true]))
      simp only [map_rconj, map_rcomm, ha_mk, hb_mk, haf_mk, hbf_mk] at h; exact h
    · have h := hrel_step (lhs := rconj (rcomm fa faf) faf) (rhs := rcomm fa faf)
        (hmem0 (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true]))
      simp only [map_rconj, map_rcomm, ha_mk, haf_mk] at h; exact h
  obtain ⟨hlaw₁, hlaw₂⟩ := nuGroup_rcomm_laws_of_powerConjugate x seq
    (fun i ↦ by fin_cases i <;> dsimp [seq] <;> assumption) hgen hpow hconj ι₁ ι₂ hrel₁ hrel₂
  let ψ : K →* NuGroup G := metacyclicNuToNu m n r s
  let τ : NuGroup G →* K := NuGroup.lift ι₁ ι₂ hlaw₁ hlaw₂
  have hleft : τ.comp ψ = MonoidHom.id K := by
    refine PresentedGroup.ext fun i ↦ ?_
    fin_cases i
    · change τ (ψ (PresentedGroup.of (0 : Fin 4))) = a
      rw [metacyclicNuToNu_of_zero, NuGroup.lift_inlHom]; exact hι₁a
    · change τ (ψ (PresentedGroup.of (1 : Fin 4))) = b
      rw [metacyclicNuToNu_of_one, NuGroup.lift_inlHom]; exact hι₁b
    · change τ (ψ (PresentedGroup.of (2 : Fin 4))) = af
      rw [metacyclicNuToNu_of_two, NuGroup.lift_inrHom]; exact hι₂a
    · change τ (ψ (PresentedGroup.of (3 : Fin 4))) = bf
      rw [metacyclicNuToNu_of_three, NuGroup.lift_inrHom]; exact hι₂b
  have hright : ψ.comp τ = MonoidHom.id (NuGroup G) := by
    refine NuGroup.hom_ext (fun g ↦ ?_) (fun g ↦ ?_)
    · have h1 : (ψ.comp τ).comp NuGroup.inlHom = NuGroup.inlHom :=
        MetacyclicGroup.hom_ext
          (by change ψ (τ (NuGroup.inlHom _)) = _; rw [NuGroup.lift_inlHom]
              rw [hι₁a]; exact metacyclicNuToNu_of_zero ..)
          (by change ψ (τ (NuGroup.inlHom _)) = _; rw [NuGroup.lift_inlHom]
              rw [hι₁b]; exact metacyclicNuToNu_of_one ..)
      exact DFunLike.congr_fun h1 g
    · have h2 : (ψ.comp τ).comp NuGroup.inrHom = NuGroup.inrHom :=
        MetacyclicGroup.hom_ext
          (by change ψ (τ (NuGroup.inrHom _)) = _; rw [NuGroup.lift_inrHom]
              rw [hι₂a]; exact metacyclicNuToNu_of_two ..)
          (by change ψ (τ (NuGroup.inrHom _)) = _; rw [NuGroup.lift_inrHom]
              rw [hι₂b]; exact metacyclicNuToNu_of_three ..)
      exact DFunLike.congr_fun h2 g
  exact MonoidHom.toMulEquiv ψ τ hleft hright

end Papers.arxiv_2510_16178
