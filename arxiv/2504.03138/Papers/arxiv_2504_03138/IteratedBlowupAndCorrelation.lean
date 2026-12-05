module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyu He, Jiaxi Nie, "Generalized
   Erdős-Rogers problems for hypergraphs", arXiv:2504.03138, https://arxiv.org/abs/2504.03138v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_03138.Conjectures
public import Papers.arxiv_2504_03138.LowerBounds
public import Papers.arxiv_2504_03138.UpperTailNotHom

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Iterated-Blowup Confirmation for $2$-Tightly Connected Hypergraphs and Negative Correlation

This module formalizes two building blocks of He and Nie (`arXiv:2504.03138` /
`arXiv:2504.03138v1`, *Generalized Erdős–Rogers problems for hypergraphs*), proved under standard
Lean axioms:

1. **Confirmation of Conjecture 1.4 (`GeneralIteratedBlowupConjecture`) for $2$-tightly connected
   hypergraphs (`main.tex` L146)**:
   - `isSubgraphOfIteratedBlowup_of_isHom`: every finite $r$-graph homomorphic to $F$ (with
     $|V(F)| \ge 2$) embeds into an $F$-iterated blowup.
   - `generalIteratedBlowupConjecture_of_isTightlyConnected_not_hom` and
     `generalIteratedBlowupConjecture_of_isTightlyConnected`: for $r \ge 3$ and $|V(F)| \ge 2$,
     every finite $2$-tightly connected $r$-graph $G$ satisfies $f_{F, G}(n) \ge n^c$ for some
     $c > 0$ and large enough $n$ if and only if $G$ is a subgraph of an $F$-iterated blowup.
2. **Finite-coloring negative correlation (`finiteColoring_neg_corr_prod`)**: product expectation
   upper bound for antitone $[0, 1]$-valued functions of color slices under uniform edge-colorings
   $S \to \mathrm{Fin}\, l$, proved by Weierstrass product induction.

## Main declarations

- `Papers.arxiv_2504_03138.isSubgraphOfIteratedBlowup_of_isHom`
- `Papers.arxiv_2504_03138.generalIteratedBlowupConjecture_of_isTightlyConnected_not_hom`
- `Papers.arxiv_2504_03138.generalIteratedBlowupConjecture_of_isTightlyConnected`
- `Papers.arxiv_2504_03138.finiteColoring_neg_corr_prod`

## Source correspondence

- `main.tex`:
  - Confirmation of Conjecture 1.4 (`conjecture:General`) for $2$-tightly connected $G$ (L146):
    `isSubgraphOfIteratedBlowup_of_isHom`,
    `generalIteratedBlowupConjecture_of_isTightlyConnected_not_hom`,
    `generalIteratedBlowupConjecture_of_isTightlyConnected`.
  - Negative correlation across color classes for Theorem 4.6 (Concluding Remarks, L369–L375):
    `finiteColoring_neg_corr_prod`.

## Formalization Notes

None for the results in this module.
-/

public section

namespace Papers.arxiv_2504_03138

open Finset TauCeti TauCeti.UniformHypergraph

universe u

/-! ### 1. Confirmation of the general iterated-blowup conjecture for 2-tightly connected $G$ -/

section IteratedBlowupConfirmation

private lemma nat_pow_le_exp_of_ge' {M : ℕ} {x : ℝ} (hx : ((M + 1 : ℕ) : ℝ) ^ (M + 1) ≤ x) :
    x ^ M ≤ Real.exp x := by
  let d : ℝ := ((M + 1 : ℕ) : ℝ)
  have hd_pos : 0 < d := by positivity
  have hx_nn : 0 ≤ x := le_trans (by positivity) hx
  have hpow_le : x ^ M ≤ (x / d) ^ (M + 1) := by
    rw [div_pow, le_div_iff₀ (pow_pos hd_pos _), pow_succ]
    exact mul_le_mul_of_nonneg_left hx (pow_nonneg hx_nn _)
  calc
    x ^ M ≤ (x / d) ^ (M + 1) := hpow_le
    _ ≤ (Real.exp (x / d)) ^ (M + 1) := pow_le_pow_left₀ (div_nonneg hx_nn hd_pos.le)
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (x / d))) _
    _ = Real.exp (((M + 1 : ℕ) : ℝ) * (x / d)) := (Real.exp_nat_mul (x / d) (M + 1)).symm
    _ = Real.exp x := by dsimp only [d]; rw [mul_div_cancel₀ _ hd_pos.ne']

private lemma not_eventually_pow_le_log_rpow {c C α : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    {N₀ : ℕ} (h : ∀ n : ℕ, N₀ ≤ n → (n : ℝ) ^ c ≤ C * (Real.log n) ^ α) : False := by
  let M : ℕ := Nat.ceil α
  have hc2 : 0 < c / 2 := half_pos hc
  let B : ℝ := C / (c / 2) ^ M + 1
  have hB_pos : 0 < B := by positivity
  let Lmin : ℝ := max 1 (max ((2 / c) * (((M + 1 : ℕ) : ℝ) ^ (M + 1))) ((2 / c) * Real.log B))
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (Real.exp Lmin))
  let n : ℕ := max 3 (max N₀ N₁)
  have hn_ge0 : N₀ ≤ n := (le_max_left _ _).trans (le_max_right _ _)
  have hn_ge1 : N₁ ≤ n := (le_max_right _ _).trans (le_max_right _ _)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hL_ge : Lmin ≤ Real.log n := (Real.le_log_iff_exp_le hn_pos).mpr (hN₁ n hn_ge1)
  set L : ℝ := Real.log n
  have hL_ge1 : 1 ≤ L := (le_max_left _ _).trans hL_ge
  have hx_ge : ((M + 1 : ℕ) : ℝ) ^ (M + 1) ≤ (c / 2) * L := by
    have hmul := mul_le_mul_of_nonneg_left
      ((le_max_left _ _).trans ((le_max_right _ _).trans hL_ge)) hc2.le
    rwa [show (c / 2) * ((2 / c) * (((M + 1 : ℕ) : ℝ) ^ (M + 1))) =
      ((M + 1 : ℕ) : ℝ) ^ (M + 1) by field_simp] at hmul
  have hexp_eq : Real.exp ((c / 2) * L) = (n : ℝ) ^ (c / 2) := by
    rw [Real.rpow_def_of_pos hn_pos, mul_comm]
  have hpow_le : (c / 2) ^ M * L ^ M ≤ (n : ℝ) ^ (c / 2) := by
    have h1 := nat_pow_le_exp_of_ge' hx_ge
    rwa [mul_pow, hexp_eq] at h1
  have hLα_le : L ^ α ≤ L ^ M := by
    simpa [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hL_ge1 (Nat.le_ceil α)
  have hCL_le : C * L ^ α ≤ (C / (c / 2) ^ M) * (n : ℝ) ^ (c / 2) := by
    have h1 : L ^ α ≤ (n : ℝ) ^ (c / 2) / (c / 2) ^ M := by
      rw [le_div_iff₀' (pow_pos hc2 M)]
      exact (mul_le_mul_of_nonneg_left hLα_le (by positivity)).trans hpow_le
    exact (mul_le_mul_of_nonneg_left h1 hC).trans_eq (by ring)
  have hB_le : B ≤ (n : ℝ) ^ (c / 2) := by
    have hmul := mul_le_mul_of_nonneg_left
      ((le_max_right _ _).trans ((le_max_right _ _).trans hL_ge)) hc2.le
    rw [show (c / 2) * ((2 / c) * Real.log B) = Real.log B by field_simp] at hmul
    exact (Real.exp_log hB_pos).symm.trans_le ((Real.exp_le_exp.mpr hmul).trans_eq hexp_eq)
  have hnc_pos : 0 < (n : ℝ) ^ (c / 2) := Real.rpow_pos_of_pos hn_pos (c / 2)
  have hstrict : (C / (c / 2) ^ M) * (n : ℝ) ^ (c / 2) < (n : ℝ) ^ c := by
    have hlt : C / (c / 2) ^ M < (n : ℝ) ^ (c / 2) := by dsimp only [B] at hB_le; linarith
    calc
      (C / (c / 2) ^ M) * (n : ℝ) ^ (c / 2) < (n : ℝ) ^ (c / 2) * (n : ℝ) ^ (c / 2) :=
        mul_lt_mul_of_pos_right hlt hnc_pos
      _ = (n : ℝ) ^ c := by rw [← Real.rpow_add hn_pos]; ring_nf
  linarith [h n hn_ge0]

private lemma embeds_congr_decEq {r : ℕ} {U V : Type*} {inst1 inst2 : DecidableEq V}
    {G : UniformHypergraph r U} {B : UniformHypergraph r V}
    (h : @UniformHypergraph.Embeds r U V inst1 G B) :
    @UniformHypergraph.Embeds r U V inst2 G B := by
  have hEq : inst1 = inst2 := Subsingleton.elim inst1 inst2
  subst hEq
  exact h

private lemma exists_embed_blowup_of_isHom_step
    {r : ℕ} {U_F : Type u} [Fintype U_F] (hUF : 2 ≤ Fintype.card U_F)
    {F : UniformHypergraph r U_F} {U_G : Type*} [Fintype U_G]
    {G : UniformHypergraph r U_G} :
    ∀ (k : ℕ) {V : Type u} (instDecV : DecidableEq V) {B : UniformHypergraph r V}
      (_hB : IsCanonIteratedBlowup F B) {ψ : U_G → V}
      (_hψ : @UniformHypergraph.IsHom r V U_G instDecV G B ψ),
      Fintype.card U_G - #(@Finset.image U_G V instDecV ψ Finset.univ) ≤ k →
      IsSubgraphOfIteratedBlowup F G
  | 0, V, instDecV, B, hB, ψ, hψ, hk => by
      classical
      let _ : DecidableEq V := instDecV
      have hle : #(Finset.univ.image ψ) ≤ Fintype.card U_G := by
        simpa using Finset.card_image_le (s := (Finset.univ : Finset U_G)) (f := ψ)
      have hcard_eq : #(Finset.univ.image ψ) = #(Finset.univ : Finset U_G) := by
        rw [Finset.card_univ]; omega
      have hinj : Function.Injective ψ := fun x y hxy ↦
        Finset.injOn_of_card_image_eq hcard_eq (Finset.mem_univ x) (Finset.mem_univ y) hxy
      rw [isSubgraphOfIteratedBlowup_def]
      exact ⟨V, B, hB, embeds_congr_decEq (isEmbed_iff.mpr ⟨hinj, hψ⟩).embeds⟩
  | k + 1, V, instDecV, B, hB, ψ, hψ, hk => by
      classical
      let _ : DecidableEq V := instDecV
      by_cases hinj : Function.Injective ψ
      · rw [isSubgraphOfIteratedBlowup_def]
        exact ⟨V, B, hB, embeds_congr_decEq (isEmbed_iff.mpr ⟨hinj, hψ⟩).embeds⟩
      · simp only [Function.Injective, not_forall] at hinj
        obtain ⟨x₁, x₂, hx_eq, hx_ne⟩ := hinj
        have h1lt : 1 < Fintype.card U_F := by omega
        have : Nontrivial U_F := Fintype.one_lt_card_iff_nontrivial.mp h1lt
        obtain ⟨a, b, hab⟩ := exists_pair_ne U_F
        let v : V := ψ x₁
        let V' : Type u := {x : V // x ≠ v} ⊕ U_F
        let instDecV' : DecidableEq V' := Classical.decEq V'
        let _ : DecidableEq V' := instDecV'
        let ψ' : U_G → V' := fun u ↦
          if u = x₁ then Sum.inr a
          else if h : ψ u = v then Sum.inr b
          else Sum.inl ⟨ψ u, h⟩
        have hproj : ∀ u : U_G, blowupProj v (ψ' u) = ψ u := fun u ↦ by
          dsimp only [ψ']
          split_ifs with h1 h2
          · subst h1; rw [blowupProj_inr]
          · rw [blowupProj_inr, h2]
          · rw [blowupProj_inl]
        have hψ'_hom : G.IsHom (blowupInsert B v F) ψ' := by
          refine isHom_iff.mpr fun e he ↦ ?_
          rw [mem_edges_blowupInsert_iff]
          left
          have hinj_e : Set.InjOn ψ e := hψ.injOn he
          have hinj_e' : Set.InjOn ψ' e := fun u₁ hu₁ u₂ hu₂ hEq ↦
            hinj_e hu₁ hu₂ (by rw [← hproj u₁, ← hproj u₂, hEq])
          refine ⟨by rw [Finset.card_image_of_injOn hinj_e', G.edge_card e he], ?_⟩
          have himg : (e.image ψ').image (blowupProj v) = e.image ψ := by
            ext w
            simp only [Finset.mem_image]
            constructor
            · rintro ⟨z, ⟨u, hu, rfl⟩, hzw⟩
              exact ⟨u, hu, (hproj u).symm.trans hzw⟩
            · rintro ⟨u, hu, huw⟩
              exact ⟨ψ' u, ⟨u, hu, rfl⟩, (hproj u).trans huw⟩
          rw [himg]
          exact hψ.image_mem he
        have himg_proj : (Finset.univ.image ψ').image (blowupProj v) = Finset.univ.image ψ := by
          ext w
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨z, ⟨u, rfl⟩, hzw⟩
            exact ⟨u, (hproj u).symm.trans hzw⟩
          · rintro ⟨u, huw⟩
            exact ⟨ψ' u, ⟨u, rfl⟩, (hproj u).trans huw⟩
        have hstrict : #(Finset.univ.image ψ) < #(Finset.univ.image ψ') := by
          rw [← himg_proj]
          by_contra hnot
          push Not at hnot
          have hcard_eq : #((Finset.univ.image ψ').image (blowupProj v)) =
              #(Finset.univ.image ψ') :=
            le_antisymm Finset.card_image_le hnot
          have hinj_proj := Finset.injOn_of_card_image_eq hcard_eq
          have hx1_mem : ψ' x₁ ∈ Finset.univ.image ψ' :=
            Finset.mem_image_of_mem ψ' (Finset.mem_univ x₁)
          have hx2_mem : ψ' x₂ ∈ Finset.univ.image ψ' :=
            Finset.mem_image_of_mem ψ' (Finset.mem_univ x₂)
          have hp1 : ψ' x₁ = Sum.inr a := by simp [ψ']
          have hx2_ne : x₂ ≠ x₁ := fun h ↦ hx_ne h.symm
          have hp2 : ψ' x₂ = Sum.inr b := by simp [ψ', hx2_ne, hx_eq.symm, v]
          have hEq := hinj_proj hx1_mem hx2_mem (by rw [hproj x₁, hproj x₂, hx_eq])
          rw [hp1, hp2] at hEq
          exact hab (Sum.inr.inj hEq)
        have hle : #(Finset.univ.image ψ') ≤ Fintype.card U_G := by
          simpa using Finset.card_image_le (s := (Finset.univ : Finset U_G)) (f := ψ')
        exact exists_embed_blowup_of_isHom_step hUF k instDecV'
          (IsCanonIteratedBlowup.step hB v) hψ'_hom (by omega)

/-- If $F$ has at least $2$ vertices and $G$ is a finite $r$-graph homomorphic to $F$, then $G$ is
a subgraph of an $F$-iterated blowup. -/
theorem isSubgraphOfIteratedBlowup_of_isHom
    {r : ℕ} {U_F : Type u} [Fintype U_F] [DecidableEq U_F] (hUF : 2 ≤ Fintype.card U_F)
    {U_G : Type*} [Finite U_G]
    {F : UniformHypergraph r U_F} {G : UniformHypergraph r U_G}
    {φ : U_G → U_F} (hφ : G.IsHom F φ) :
    IsSubgraphOfIteratedBlowup F G := by
  let _ : Fintype U_G := Fintype.ofFinite U_G
  exact exists_embed_blowup_of_isHom_step hUF (Fintype.card U_G - #(Finset.univ.image φ))
    ‹DecidableEq U_F› IsCanonIteratedBlowup.base hφ le_rfl

/-- For $r \ge 3$, if $G$ is $2$-tightly connected and not homomorphic to $F$ (with $U_F$
nonempty), then neither $f_{F, G}(n) \ge n^c$ (for $c > 0$) nor `IsSubgraphOfIteratedBlowup F G`
holds. -/
theorem generalIteratedBlowupConjecture_of_isTightlyConnected_not_hom
    {r : ℕ} (hr : 3 ≤ r) {U_F U_G : Type*}
    [Fintype U_F] [DecidableEq U_F] [Nonempty U_F] [Finite U_G]
    {F : UniformHypergraph r U_F} {G : UniformHypergraph r U_G}
    (hconn : IsTightlyConnected G 2) (hnot : ¬ ∃ φ : U_G → U_F, G.IsHom F φ) :
    (∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (n : ℝ) ^ c ≤ (erdosRogersNumber F G n : ℝ)) ↔
      IsSubgraphOfIteratedBlowup F G := by
  refine ⟨fun ⟨c, hc, N₁, hN₁⟩ ↦ False.elim ?_,
    erdosRogersNumber_ge_pow_of_isSubgraphOfIteratedBlowup (by omega : 2 ≤ r)⟩
  obtain ⟨C, hC, hup⟩ := erdosRogersNumber_le_log_pow_alphaExp hr F
  obtain ⟨N₂, hN₂⟩ := hup G hconn hnot
  exact not_eventually_pow_le_log_rpow hc hC.le (N₀ := max N₁ N₂) fun n hn ↦
    (hN₁ n ((le_max_left _ _).trans hn)).trans (hN₂ n ((le_max_right _ _).trans hn))

/-- Two-branch iterated-blowup equivalence for $2$-tightly connected hypergraphs: for $r \ge 3$,
any finite $r$-graph $F$ with $|V(F)| \ge 2$ (in particular any $F$ with at least one edge), and
any finite $2$-tightly connected $r$-graph $G$, $f_{F, G}(n) \ge n^c$ for some $c > 0$ and large
enough $n$ if and only if $G$ is a subgraph of an $F$-iterated blowup. -/
theorem generalIteratedBlowupConjecture_of_isTightlyConnected
    {r : ℕ} (hr : 3 ≤ r) {U_F : Type u} {U_G : Type*}
    [Fintype U_F] (hUF : 2 ≤ Fintype.card U_F) [Finite U_G]
    {F : UniformHypergraph r U_F} {G : UniformHypergraph r U_G}
    (hconn : IsTightlyConnected G 2) :
    (∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (n : ℝ) ^ c ≤ (erdosRogersNumber F G n : ℝ)) ↔
      IsSubgraphOfIteratedBlowup F G := by
  classical
  have : Nonempty U_F := Fintype.card_pos_iff.mp (by omega)
  by_cases hhom : ∃ φ : U_G → U_F, G.IsHom F φ
  · rcases hhom with ⟨φ, hφ⟩
    have hsub : IsSubgraphOfIteratedBlowup F G := isSubgraphOfIteratedBlowup_of_isHom hUF hφ
    exact ⟨fun _ ↦ hsub,
      erdosRogersNumber_ge_pow_of_isSubgraphOfIteratedBlowup (by omega : 2 ≤ r)⟩
  · exact generalIteratedBlowupConjecture_of_isTightlyConnected_not_hom hr hconn hhom

end IteratedBlowupConfirmation

/-! ### 2. Finite-coloring negative correlation -/

section NegativeCorrelation

private lemma weierstrass_prod_sub_le {α : Type*} [DecidableEq α] (T : Finset α) (A δ : α → ℝ)
    (hδ0 : ∀ t ∈ T, 0 ≤ δ t) (hδA : ∀ t ∈ T, δ t ≤ A t) :
    (∏ t ∈ T, A t) - (∑ c ∈ T, δ c * (∏ t ∈ T.erase c, A t)) ≤ ∏ t ∈ T, (A t - δ t) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have hδ0_S : ∀ t ∈ S, 0 ≤ δ t := fun t ht ↦ hδ0 t (mem_insert_of_mem ht)
    have hδA_S : ∀ t ∈ S, δ t ≤ A t := fun t ht ↦ hδA t (mem_insert_of_mem ht)
    have hstep := mul_le_mul_of_nonneg_left (ih hδ0_S hδA_S)
      (sub_nonneg.mpr (hδA a (mem_insert_self a S)))
    rw [prod_insert ha, prod_insert ha, sum_insert ha, erase_insert ha]
    have hsum_eq : ∑ c ∈ S, δ c * (∏ t ∈ (insert a S).erase c, A t) =
        A a * ∑ c ∈ S, δ c * (∏ t ∈ S.erase c, A t) := by
      rw [mul_sum]
      refine sum_congr rfl fun c hc ↦ ?_
      have hca : c ≠ a := fun h ↦ ha (h ▸ hc)
      have ha_ne : a ∉ S.erase c := fun h ↦ ha (mem_of_mem_erase h)
      have her : (insert a S).erase c = insert a (S.erase c) := by
        ext x; by_cases hxa : x = a <;> simp [hxa, hca.symm]
      rw [her, prod_insert ha_ne]; ring
    rw [hsum_eq]
    have hextra : 0 ≤ δ a * ∑ c ∈ S, δ c * (∏ t ∈ S.erase c, A t) :=
      mul_nonneg (hδ0 a (mem_insert_self a S)) (sum_nonneg fun c hc ↦
        mul_nonneg (hδ0_S c hc) (prod_nonneg fun t ht ↦
          (hδ0_S t (mem_of_mem_erase ht)).trans (hδA_S t (mem_of_mem_erase ht))))
    linarith

private lemma finiteColoring_neg_corr_prod_fin {m l : ℕ} (hl : 1 ≤ l) (T : Finset (Fin l))
    (f : Fin l → (Fin m → Bool) → ℝ) (hf_anti : ∀ t, Antitone (f t))
    (hf_range : ∀ t x, f t x ∈ Set.Icc (0 : ℝ) 1) :
    (∑ β : Fin m → Fin l, ∏ t ∈ T, f t (fun i ↦ decide (β i = t))) / ((l : ℝ) ^ m) ≤
    ∏ t ∈ T, ((∑ β : Fin m → Fin l, f t (fun i ↦ decide (β i = t))) / ((l : ℝ) ^ m)) := by
  induction m with
  | zero =>
    have : Unique (Fin 0 → Fin l) := Pi.uniqueOfIsEmpty _
    simp
  | succ m ih =>
    have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
    let fAvg : Fin l → (Fin m → Bool) → ℝ := fun t x ↦
      (∑ c : Fin l, f t (Fin.cons (decide (c = t)) x)) / (l : ℝ)
    have hfAvg_anti : ∀ t, Antitone (fAvg t) := fun t x y hxy ↦
      div_le_div_of_nonneg_right (sum_le_sum fun _ _ ↦
        hf_anti t fun i ↦ Fin.cases le_rfl (fun j ↦ hxy j) i) hl_pos.le
    have hfAvg_range : ∀ t x, fAvg t x ∈ Set.Icc (0 : ℝ) 1 := fun t x ↦
      ⟨div_nonneg (sum_nonneg fun _ _ ↦ (hf_range t _).1) hl_pos.le,
       (div_le_one hl_pos).mpr ((sum_le_sum fun _ _ ↦ (hf_range t _).2).trans_eq (by simp))⟩
    have hcons_slice : ∀ (c : Fin l) (β' : Fin m → Fin l) (t : Fin l),
        (fun i : Fin (m + 1) ↦ decide (Fin.cons (α := fun _ ↦ Fin l) c β' i = t)) =
          Fin.cons (decide (c = t)) (fun j : Fin m ↦ decide (β' j = t)) :=
      fun _ _ _ ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
    have hsum_split : ∀ G : (Fin (m + 1) → Fin l) → ℝ,
        ∑ β : Fin (m + 1) → Fin l, G β =
          ∑ β' : Fin m → Fin l, ∑ c : Fin l, G (Fin.cons (α := fun _ ↦ Fin l) c β') := fun G ↦ by
      rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (m + 1) ↦ Fin l) G,
        Fintype.sum_prod_type, sum_comm]; rfl
    have hpointwise : ∀ β' : Fin m → Fin l,
        (∑ c : Fin l, ∏ t ∈ T,
          f t (Fin.cons (decide (c = t)) (fun j ↦ decide (β' j = t)))) / (l : ℝ) ≤
        ∏ t ∈ T, fAvg t (fun j ↦ decide (β' j = t)) := fun β' ↦ by
      let x : Fin l → Fin m → Bool := fun t j ↦ decide (β' j = t)
      let A : Fin l → ℝ := fun t ↦ f t (Fin.cons false (x t))
      let B : Fin l → ℝ := fun t ↦ f t (Fin.cons true (x t))
      let δ : Fin l → ℝ := fun t ↦ (A t - B t) / (l : ℝ)
      have hBA : ∀ t : Fin l, B t ≤ A t := fun t ↦
        hf_anti t fun i ↦ Fin.cases (by simp) (fun _ ↦ le_rfl) i
      have hB0 : ∀ t : Fin l, 0 ≤ B t := fun t ↦ (hf_range t _).1
      have hδ0 : ∀ t ∈ T, 0 ≤ δ t := fun t _ ↦ div_nonneg (sub_nonneg.mpr (hBA t)) hl_pos.le
      have hδA : ∀ t ∈ T, δ t ≤ A t := fun t _ ↦ by
        dsimp only [δ]; rw [div_le_iff₀ hl_pos]
        have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
        have hA0 : 0 ≤ A t := (hB0 t).trans (hBA t)
        nlinarith [hB0 t]
      have hfAvg_eq : ∀ t : Fin l, fAvg t (x t) = A t - δ t := fun t ↦ by
        dsimp only [fAvg, A, B, δ]
        rw [← add_sum_erase _ _ (mem_univ t)]
        have herase : ∑ c ∈ (univ : Finset (Fin l)).erase t,
            f t (Fin.cons (decide (c = t)) (x t)) = ((l : ℝ) - 1) * f t (Fin.cons false (x t)) := by
          rw [sum_congr (g := fun _ ↦ f t (Fin.cons false (x t))) rfl
            fun c hc ↦ by simp [ne_of_mem_erase hc], sum_const, nsmul_eq_mul,
            card_erase_of_mem (mem_univ t), card_univ, Fintype.card_fin, Nat.cast_sub hl,
            Nat.cast_one]
        simp only [decide_true]; rw [herase]; field_simp; ring
      have hprod_c : ∀ c : Fin l,
          (∏ t ∈ T, f t (Fin.cons (decide (c = t)) (x t))) =
            (∏ t ∈ T, A t) - if c ∈ T then (A c - B c) * (∏ t ∈ T.erase c, A t) else 0 := fun c ↦ by
        by_cases hc : c ∈ T
        · simp only [hc, ↓reduceIte]
          rw [← mul_prod_erase T _ hc, ← mul_prod_erase T A hc]
          have herase : ∏ t ∈ T.erase c, f t (Fin.cons (decide (c = t)) (x t)) =
              ∏ t ∈ T.erase c, A t :=
            prod_congr rfl fun t ht ↦ by simp [A, (ne_of_mem_erase ht).symm]
          simp only [decide_true]; rw [herase]; dsimp only [B]; ring
        · simp only [hc, ↓reduceIte, sub_zero]
          exact prod_congr rfl fun t ht ↦ by simp [A, show c ≠ t from fun h ↦ hc (h ▸ ht)]
      have hsum_lhs :
          (∑ c : Fin l, ∏ t ∈ T, f t (Fin.cons (decide (c = t)) (x t))) / (l : ℝ) =
            (∏ t ∈ T, A t) - ∑ c ∈ T, δ c * (∏ t ∈ T.erase c, A t) := by
        rw [sum_congr rfl fun c _ ↦ hprod_c c, sum_sub_distrib, sum_const, nsmul_eq_mul,
          card_univ, Fintype.card_fin, sum_ite_mem, univ_inter, sub_div,
          mul_div_cancel_left₀ _ hl_pos.ne', sum_div]
        exact congrArg _ (sum_congr rfl fun _ _ ↦ by dsimp only [δ]; ring)
      rw [hsum_lhs]
      exact (weierstrass_prod_sub_le T A δ hδ0 hδA).trans_eq
        (prod_congr rfl fun t _ ↦ (hfAvg_eq t).symm)
    have hlhs_eq :
        (∑ β : Fin (m + 1) → Fin l, ∏ t ∈ T, f t (fun i ↦ decide (β i = t))) /
          ((l : ℝ) ^ (m + 1)) =
        (∑ β' : Fin m → Fin l, (∑ c : Fin l, ∏ t ∈ T,
          f t (Fin.cons (decide (c = t)) (fun j ↦ decide (β' j = t)))) / (l : ℝ)) /
          ((l : ℝ) ^ m) := by
      rw [hsum_split, pow_succ', ← div_div, sum_div]
      exact congrArg (· / _) (sum_congr rfl fun _ _ ↦ congrArg (· / _)
        (sum_congr rfl fun _ _ ↦ prod_congr rfl fun _ _ ↦ by rw [hcons_slice]))
    have hrhs_eq : ∀ t : Fin l,
        (∑ β : Fin (m + 1) → Fin l, f t (fun i ↦ decide (β i = t))) / ((l : ℝ) ^ (m + 1)) =
        (∑ β' : Fin m → Fin l, fAvg t (fun j ↦ decide (β' j = t))) / ((l : ℝ) ^ m) := fun t ↦ by
      rw [hsum_split, pow_succ', ← div_div, sum_div]
      exact congrArg (· / _) (sum_congr rfl fun _ _ ↦ congrArg (· / _)
        (sum_congr rfl fun _ _ ↦ by rw [hcons_slice]))
    rw [hlhs_eq]
    exact (div_le_div_of_nonneg_right (sum_le_sum fun β' _ ↦ hpointwise β') (by positivity)).trans
      ((ih fAvg hfAvg_anti hfAvg_range).trans_eq (prod_congr rfl fun t _ ↦ (hrhs_eq t).symm))

/-- **Finite-coloring negative correlation**: for any finite index type `S`, `l ≥ 1`, color subset
`T : Finset (Fin l)`, and antitone `[0, 1]`-valued functions `f t : (S → Bool) → ℝ`, the average
of `∏ t ∈ T, f t (fun s ↦ decide (β s = t))` over uniform `β : S → Fin l` is at most the product
of the individual averages. -/
theorem finiteColoring_neg_corr_prod {S : Type*} [Fintype S] [DecidableEq S]
    {l : ℕ} (hl : 1 ≤ l) (T : Finset (Fin l)) (f : Fin l → (S → Bool) → ℝ)
    (hf_anti : ∀ t, Antitone (f t)) (hf_range : ∀ t x, f t x ∈ Set.Icc (0 : ℝ) 1) :
    (∑ β : S → Fin l, ∏ t ∈ T, f t (fun s ↦ decide (β s = t))) / ((l : ℝ) ^ Fintype.card S) ≤
    ∏ t ∈ T, ((∑ β : S → Fin l, f t (fun s ↦ decide (β s = t))) / ((l : ℝ) ^ Fintype.card S)) := by
  let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  let eFun : (Fin (Fintype.card S) → Fin l) ≃ (S → Fin l) := Equiv.arrowCongr e (Equiv.refl _)
  let f' : Fin l → (Fin (Fintype.card S) → Bool) → ℝ := fun t x ↦ f t (x ∘ e.symm)
  have hlhs : ∑ β : S → Fin l, ∏ t ∈ T, f t (fun s ↦ decide (β s = t)) =
      ∑ β' : Fin (Fintype.card S) → Fin l, ∏ t ∈ T, f' t (fun i ↦ decide (β' i = t)) := by
    rw [← Equiv.sum_comp eFun]; rfl
  have hrhs : ∀ t : Fin l, ∑ β : S → Fin l, f t (fun s ↦ decide (β s = t)) =
      ∑ β' : Fin (Fintype.card S) → Fin l, f' t (fun i ↦ decide (β' i = t)) := fun t ↦ by
    rw [← Equiv.sum_comp eFun]; rfl
  rw [hlhs]
  exact (finiteColoring_neg_corr_prod_fin hl T f'
    (fun t _ _ hxy ↦ hf_anti t fun s ↦ hxy (e.symm s))
    (fun t x ↦ hf_range t (x ∘ e.symm))).trans_eq (prod_congr rfl fun t _ ↦ by rw [hrhs t])

end NegativeCorrelation

end Papers.arxiv_2504_03138
