module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hangyang Meng, Yuting Yang, "Connectivity
   of $p$-subgroup posets with irreducible characters", arXiv:2512.22410,
   https://arxiv.org/abs/2512.22410. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.PGroup.AgemoOhm
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.SupIndep
public import Papers.arxiv_2512_22410.BrownPoset
public import Papers.arxiv_2512_22410.CharacterTools

import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.GroupTheory.Sylow

/-!
# Theorems A and B: Reduction to Sylow Subgroups and Disconnectedness of $\Gamma_p(G)$

This module formalizes the direct-product connectivity lemma, the subgroup reduction lemma,
Theorem A, the remark for Sylow subgroups with at least two subgroups of order $p$, and Theorem B
from Sections 1–3 of Hangyang Meng and Yuting Yang, *Connectivity of $p$-subgroup posets with
irreducible characters* (`arXiv:2512.22410`).

## Main declarations

* `posetConnected_gamma_pe_of_direct_product`,
  `posetConnected_gamma_pe_of_mulEquiv_prod_zmod_pow`, `posetConnected_gamma_pe_of_elemAbelian`:
  connectivity of $\Gamma_{p,e}(G)$ for internal direct products of $p$-subgroups of index at
  least $p^{e+1}$, and the specializations to $C_{p^{e+1}} \times C_{p^{e+1}}$ and elementary
  abelian groups of order $p^{e+2}$.
* `gamma_pe_piZero_eq_range_of_subgroup`, `card_piZero_gamma_pe_le_of_subgroup`,
  `posetConnected_gamma_pe_of_subgroup_connected`: reduction of $\pi_0 \Gamma_{p,e}(G)$ to a
  subgroup $H \le G$ of order at least $p^{e+1}$ inside a finite $p$-group $G$.
* `gammaSylowFiber`, `theoremA_card_eq_mul_and_le`, `theoremA_of_subgroup`: Theorem A, relating
  $|\pi_0 \Gamma_{p,e}(G)|$, $|\pi_0 \mathfrak{X}(P)|$, $|\pi_0 \Gamma_{p,e}(P)|$, and
  $|\pi_0 \mathcal{S}_{p,e}(G)|$.
* `exists_mulEquiv_zmod_prod_of_not_unique_order_p`, `theoremB_of_not_unique_order_p`,
  `theoremB_card_of_unique_order_p`, `theoremB_disconnected_iff`: Theorem B, characterizing when
  $\Gamma_p(G)$ is disconnected and counting its connected components via a poset homotopy
  equivalence when a Sylow $p$-subgroup has a unique subgroup of order $p$.

## Source correspondence

* Section 2, Lemma 3: `posetConnected_gamma_pe_of_direct_product`.
* Section 2, Lemma 4: `gamma_pe_piZero_eq_range_of_subgroup`,
  `card_piZero_gamma_pe_le_of_subgroup`, `posetConnected_gamma_pe_of_subgroup_connected`.
* Section 1 & Section 2, Theorem A: `gammaSylowFiber`,
  `theoremA_card_eq_mul_and_le`, `theoremA_of_subgroup`.
* Section 1 & Section 3, Remark and Theorem B:
  `exists_mulEquiv_zmod_prod_of_not_unique_order_p`, `theoremB_of_not_unique_order_p`,
  `theoremB_card_of_unique_order_p`, `theoremB_disconnected_iff`.

## Implementation notes

* In Lemma 3, the proof here factors each character directly as $\mu \times \nu$ on
  $M_i \times T_i$ and replaces $\nu$ by $1_{T_i}$, preserving the left constituent $\mu$
  without requiring $\nu(1) = 1$. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2512_22410

/-! ### 1. Direct Products of `p`-Subgroups -/

section DirectProduct

private theorem commute_of_normal_disjoint {G : Type*} [Group G] {A B : Subgroup G}
    (hA : A.Normal) (hB : B.Normal) (hdisj : Disjoint A B) :
    ∀ a ∈ A, ∀ b ∈ B, Commute a b := by
  intro a ha b hb
  have h1 : a * b * a⁻¹ * b⁻¹ ∈ A := by
    simpa [mul_assoc] using A.mul_mem ha (hA.conj_mem a⁻¹ (A.inv_mem ha) b)
  have h2 : a * b * a⁻¹ * b⁻¹ ∈ B := B.mul_mem (hB.conj_mem b hb a) (B.inv_mem hb)
  have hmem : a * b * a⁻¹ * b⁻¹ = 1 :=
    Subgroup.mem_bot.mp (hdisj.eq_bot ▸ (⟨h1, h2⟩ : _ ∈ A ⊓ B))
  change a * b = b * a
  calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
    _ = 1 * (b * a) := by rw [hmem]
    _ = b * a := one_mul _

private theorem isPGroup_sup_of_disjoint_commute {G : Type*} [Group G] {p : ℕ} {A B : Subgroup G}
    (hdisj : A ⊓ B = ⊥) (hcomm : ∀ a ∈ A, ∀ b ∈ B, Commute a b)
    (hA : IsPGroup p A) (hB : IsPGroup p B) :
    IsPGroup p ↥(A ⊔ B) := by
  have hprod : IsPGroup p (A × B) := by
    intro ⟨a, b⟩
    obtain ⟨m, hm⟩ := hA a
    obtain ⟨n, hn⟩ := hB b
    refine ⟨m + n, Prod.ext ?_ ?_⟩
    · change a ^ (p ^ (m + n)) = 1
      rw [pow_add, pow_mul, hm, one_pow]
    · change b ^ (p ^ (m + n)) = 1
      rw [pow_add, mul_comm (p ^ m), pow_mul, hn, one_pow]
  exact hprod.of_surjective (internalProdMulEquiv hdisj hcomm).toMonoidHom
    (internalProdMulEquiv hdisj hcomm).surjective

private theorem isPGroup_top_of_direct_product {G : Type*} [Group G] {p s : ℕ}
    (T : Fin s → Subgroup G) (hnorm : ∀ i, (T i).Normal) (hindep : iSupIndep T)
    (hsup : ⨆ i, T i = ⊤) (hp : ∀ i, IsPGroup p (T i)) :
    IsPGroup p G := by
  let pref : ℕ → Subgroup G := fun k => ⨆ (i : Fin s) (_ : i.1 < k), T i
  have hpref : ∀ k ≤ s, IsPGroup p (pref k) := by
    intro k hk
    induction k with
    | zero =>
      have hbot : pref 0 = ⊥ := by simp [pref]
      rw [hbot]
      intro ⟨x, hx⟩
      exact ⟨0, Subtype.ext (by simpa using Subgroup.mem_bot.mp hx)⟩
    | succ k ih =>
      have hks : k < s := Nat.lt_of_succ_le hk
      let i : Fin s := ⟨k, hks⟩
      have hsucc : pref (k + 1) = pref k ⊔ T i := by
        refine le_antisymm (iSup₂_le fun j hj => ?_) (sup_le
          (iSup₂_le fun j hj => le_iSup₂_of_le j (Nat.lt_succ_of_lt hj) le_rfl)
          (le_iSup₂_of_le i (Nat.lt_succ_self k) le_rfl))
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact le_sup_of_le_left (le_iSup₂_of_le j hlt le_rfl)
        · have hji : j = i := Fin.ext heq
          rw [hji]; exact le_sup_right
      have hleM : pref k ≤ ⨆ (j : Fin s) (_ : j ≠ i), T j :=
        iSup₂_le fun j hj =>
          le_iSup₂_of_le j (fun h => Nat.ne_of_lt hj (congrArg Fin.val h)) le_rfl
      have hdisj : pref k ⊓ T i = ⊥ := disjoint_iff.mp ((hindep i).symm.mono_left hleM)
      have hcomm : ∀ a ∈ pref k, ∀ b ∈ T i, Commute a b := by
        have hcent : pref k ≤ Subgroup.centralizer (T i : Set G) :=
          iSup₂_le fun j hj a ha b hb => (commute_of_normal_disjoint (hnorm i) (hnorm j)
            (hindep.pairwiseDisjoint (fun h => Nat.ne_of_lt hj (congrArg Fin.val h.symm)))
            b hb a ha).eq
        exact fun a ha b hb => (hcent ha b hb).symm
      rw [hsucc]
      exact isPGroup_sup_of_disjoint_commute hdisj hcomm (ih (Nat.le_of_succ_le hk)) (hp i)
  have hprefs : pref s = ⊤ :=
    le_antisymm le_top (hsup ▸ iSup_le fun j => le_iSup₂_of_le j j.isLt le_rfl)
  have htop : IsPGroup p (⊤ : Subgroup G) := hprefs ▸ hpref s le_rfl
  exact htop.of_surjective (Subgroup.topEquiv (G := G)).toMonoidHom
    (Subgroup.topEquiv (G := G)).surjective

/-- If a finite group `G` is an internal direct product of `s ≥ 2` normal `p`-subgroups `T_i`
each of index at least `p ^ (e + 1)`, then `Γ_{p,e}(G)` is connected. -/
theorem posetConnected_gamma_pe_of_direct_product {G : Type*} [Group G] [Finite G]
    {p e s : ℕ} [hpPrime : Fact p.Prime] (hs : 2 ≤ s) (T : Fin s → Subgroup G)
    (hnorm : ∀ i, (T i).Normal) (hindep : iSupIndep T) (hsup : ⨆ i, T i = ⊤)
    (hp : ∀ i, IsPGroup p (T i)) (hidx : ∀ i, p ^ (e + 1) ≤ (T i).index) :
    PosetConnected (Gamma_pe G p e) := by
  have hGp : IsPGroup p G := isPGroup_top_of_direct_product T hnorm hindep hsup hp
  let M : Fin s → Subgroup G := fun i => ⨆ (j : Fin s) (_ : j ≠ i), T j
  have hMdisj : ∀ i, M i ⊓ T i = ⊥ := fun i => (hindep i).symm.eq_bot
  have hMcomm : ∀ i, ∀ a ∈ M i, ∀ b ∈ T i, Commute a b := fun i => by
    have hcent : M i ≤ Subgroup.centralizer (T i : Set G) := iSup₂_le fun j hj a ha b hb =>
      (commute_of_normal_disjoint (hnorm i) (hnorm j)
        (hindep.pairwiseDisjoint hj.symm) b hb a ha).eq
    exact fun a ha b hb => (hcent ha b hb).symm
  have hMsup : ∀ i, M i ⊔ T i = ⊤ := fun i => by
    rw [eq_top_iff, ← hsup]
    refine iSup_le fun j => ?_
    by_cases hji : j = i
    · rw [hji]; exact le_sup_right
    · exact le_sup_of_le_left (le_iSup₂_of_le j hji le_rfl)
  have hMcard : ∀ i, Nat.card ↥(M i) = (T i).index := fun i => by
    have heqv : M i × T i ≃* ↥(⊤ : Subgroup G) :=
      (internalProdMulEquiv (hMdisj i) (hMcomm i)).trans (MulEquiv.subgroupCongr (hMsup i))
    have hmul : Nat.card ↥(T i) * Nat.card ↥(M i) = Nat.card ↥(T i) * (T i).index := by
      rw [mul_comm, ← Nat.card_prod, Nat.card_congr heqv.toEquiv,
        Nat.card_congr Subgroup.topEquiv.toEquiv, Subgroup.card_mul_index]
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos hmul
  have hMgt : ∀ i, p ^ e < Nat.card ↥(M i) := fun i => hMcard i ▸
    lt_of_lt_of_le (Nat.pow_lt_pow_right hpPrime.out.one_lt (Nat.lt_succ_self e)) (hidx i)
  have hGgt : p ^ e < Nat.card ↥(⊤ : Subgroup G) :=
    lt_of_lt_of_le (hMgt ⟨0, by omega⟩) (Subgroup.card_le_of_le le_top)
  let G_top : S_pe G p e := ⟨⊤, hGp.to_subgroup ⊤, hGgt⟩
  let pref : ℕ → Subgroup G := fun k => ⨆ (i : Fin s) (_ : i.1 < k), T i
  have hstep : ∀ (χ₀ : TauCeti.irreducibleCharacters ℂ (⊤ : Subgroup G)) (k : ℕ), k ≤ s →
      ∃ χ : TauCeti.irreducibleCharacters ℂ (⊤ : Subgroup G),
        posetCompRel (Gamma_pe G p e) ⟨G_top, χ₀⟩ ⟨G_top, χ⟩ ∧
        ∀ x ∈ pref k, ∀ y : (⊤ : Subgroup G), χ.1 (⟨x, Subgroup.mem_top x⟩ * y) = χ.1 y := by
    intro χ₀ k hk
    induction k with
    | zero =>
      refine ⟨χ₀, posetCompRel_refl _, fun x hx y => ?_⟩
      have hbot : pref 0 = ⊥ := by simp [pref]
      rw [hbot, Subgroup.mem_bot] at hx
      subst hx
      have h1 : (⟨1, Subgroup.mem_top 1⟩ : ↥(⊤ : Subgroup G)) * y = y := Subtype.ext (one_mul y.1)
      rw [h1]
    | succ k ih =>
      obtain ⟨χ, hrel, hinv⟩ := ih (Nat.le_of_succ_le hk)
      let i : Fin s := ⟨k, Nat.lt_of_succ_le hk⟩
      let eTop : ↥(M i ⊔ T i) ≃* ↥(⊤ : Subgroup G) := MulEquiv.subgroupCongr (hMsup i)
      obtain ⟨μ, ν, hχ⟩ := exists_internalProdIrredChar_eq (hMdisj i) (hMcomm i)
        (transportIrredChar eTop.symm χ)
      let χ' : TauCeti.irreducibleCharacters ℂ (⊤ : Subgroup G) :=
        transportIrredChar eTop
          (internalProdIrredChar (hMdisj i) (hMcomm i) μ (trivialIrredChar (T i)))
      have hχ_mul : ∀ (a : M i) (b : T i),
          χ.1 ⟨a.1 * b.1, Subgroup.mem_top _⟩ = μ.1 a * ν.1 b := fun a b => by
        have h1 := congrFun (congrArg Subtype.val hχ) ⟨a.1 * b.1, Subgroup.mul_mem_sup a.2 b.2⟩
        rwa [transportIrredChar_apply, internalProdIrredChar_apply_mul] at h1
      have hχ'_mul : ∀ (a : M i) (b : T i),
          χ'.1 ⟨a.1 * b.1, Subgroup.mem_top _⟩ = μ.1 a := fun a b => by
        have harg : eTop.symm ⟨a.1 * b.1, Subgroup.mem_top _⟩ =
            ⟨a.1 * b.1, Subgroup.mul_mem_sup a.2 b.2⟩ := Subtype.ext rfl
        rw [transportIrredChar_apply, harg, internalProdIrredChar_apply_mul,
          trivialIrredChar_apply, mul_one]
      let Mi_s : S_pe G p e := ⟨M i, hGp.to_subgroup (M i), hMgt i⟩
      have hle_of : ∀ (η : TauCeti.irreducibleCharacters ℂ (⊤ : Subgroup G))
          (τ : TauCeti.irreducibleCharacters ℂ (T i)),
          (∀ (a : M i) (b : T i), η.1 ⟨a.1 * b.1, Subgroup.mem_top _⟩ = μ.1 a * τ.1 b) →
          (⟨Mi_s, μ⟩ : Gamma_pe G p e) ≤ ⟨G_top, η⟩ := fun η τ hmul => by
        refine ⟨le_top, ?_⟩
        have hres : restrictIrredChar (le_top : M i ≤ ⊤) η =
            restrictIrredChar le_sup_left
              (internalProdIrredChar (hMdisj i) (hMcomm i) μ τ) := by
          ext a
          rw [restrictIrredChar_apply, restrictIrredChar_apply]
          have h1 : (⟨a.1, Subgroup.mem_top _⟩ : ↥(⊤ : Subgroup G)) =
              ⟨a.1 * (1 : T i).1, Subgroup.mem_top _⟩ := Subtype.ext (mul_one a.1).symm
          have h2 : (⟨a.1, (le_sup_left : M i ≤ M i ⊔ T i) a.2⟩ : ↥(M i ⊔ T i)) =
              ⟨a.1 * (1 : T i).1, Subgroup.mul_mem_sup a.2 (1 : T i).2⟩ :=
            Subtype.ext (mul_one a.1).symm
          rw [h1, hmul a 1, h2, internalProdIrredChar_apply_mul]
        rw [hres]
        exact charInnerProd_internalProdIrredChar_left_ne_zero (hMdisj i) (hMcomm i) μ τ
      have hle1 := hle_of χ ν hχ_mul
      have hle2 := hle_of χ' (trivialIrredChar (T i)) (fun a b => by simp [hχ'_mul])
      have hrel' : posetCompRel (Gamma_pe G p e) ⟨G_top, χ₀⟩ ⟨G_top, χ'⟩ :=
        posetCompRel_trans hrel (posetCompRel_trans (posetCompRel_symm (posetCompRel_of_le hle1))
          (posetCompRel_of_le hle2))
      let K_inv : Subgroup G :=
        { carrier := {x : G | ∀ y : (⊤ : Subgroup G), χ'.1 (⟨x, Subgroup.mem_top x⟩ * y) = χ'.1 y}
          one_mem' := fun y => congrArg χ'.1 (Subtype.ext (one_mul y.1))
          mul_mem' := fun {a b} ha hb y => by
            have hmul : (⟨a * b, Subgroup.mem_top _⟩ : ↥(⊤ : Subgroup G)) * y =
                ⟨a, Subgroup.mem_top _⟩ * (⟨b, Subgroup.mem_top _⟩ * y) := by
              ext; simp [mul_assoc]
            rw [hmul, ha, hb]
          inv_mem' := fun {a} ha y => by
            have hmul : (⟨a, Subgroup.mem_top _⟩ : ↥(⊤ : Subgroup G)) *
                (⟨a⁻¹, Subgroup.mem_top _⟩ * y) = y := by ext; simp
            rw [← ha (⟨a⁻¹, Subgroup.mem_top _⟩ * y), hmul] }
      have hdecomp : ∀ y : (⊤ : Subgroup G),
          ∃ (a : M i) (b : T i), y = ⟨a.1 * b.1, Subgroup.mem_top _⟩ := fun y => by
        obtain ⟨⟨a, b⟩, hab⟩ :=
          (internalProdMulEquiv (hMdisj i) (hMcomm i)).surjective (eTop.symm y)
        refine ⟨a, b, Subtype.ext ?_⟩
        rw [← internalProdMulEquiv_apply (hMdisj i) (hMcomm i) a b, hab]
        rfl
      have hpref_le : pref k ≤ K_inv := by
        intro x hx y
        have hleM : pref k ≤ M i := iSup₂_le fun j hj =>
          le_iSup₂_of_le j (fun h => Nat.ne_of_lt hj (congrArg Fin.val h)) le_rfl
        have hxM : x ∈ M i := hleM hx
        obtain ⟨a, b, rfl⟩ := hdecomp y
        obtain ⟨d, hdpos, -, hd⟩ := irredChar_one_eq_nat ν
        have hν1 : ν.1 1 ≠ 0 := hd ▸ Nat.cast_ne_zero.mpr hdpos.ne'
        have hμeq : μ.1 (⟨x, hxM⟩ * a) = μ.1 a := by
          apply mul_right_cancel₀ hν1
          have h1 : (⟨(⟨x, hxM⟩ * a : M i).1 * (1 : T i).1, Subgroup.mem_top _⟩ :
              ↥(⊤ : Subgroup G)) =
              ⟨x, Subgroup.mem_top _⟩ * ⟨a.1 * (1 : T i).1, Subgroup.mem_top _⟩ := by ext; simp
          rw [← hχ_mul (⟨x, hxM⟩ * a) 1, h1, hinv x hx _, hχ_mul a 1]
        have h2 : (⟨x, Subgroup.mem_top _⟩ : ↥(⊤ : Subgroup G)) *
            ⟨a.1 * b.1, Subgroup.mem_top _⟩ =
            ⟨(⟨x, hxM⟩ * a : M i).1 * b.1, Subgroup.mem_top _⟩ := by ext; simp [mul_assoc]
        rw [h2, hχ'_mul (⟨x, hxM⟩ * a) b, hμeq, hχ'_mul a b]
      have hTi_le : T i ≤ K_inv := by
        intro x hx y
        obtain ⟨a, b, rfl⟩ := hdecomp y
        have h2 : (⟨x, Subgroup.mem_top _⟩ : ↥(⊤ : Subgroup G)) *
            ⟨a.1 * b.1, Subgroup.mem_top _⟩ =
            ⟨a.1 * (⟨x, hx⟩ * b : T i).1, Subgroup.mem_top _⟩ := by
          ext
          change x * (a.1 * b.1) = a.1 * (x * b.1)
          rw [← mul_assoc, ← (hMcomm i a.1 a.2 x hx).eq, mul_assoc]
        rw [h2, hχ'_mul a (⟨x, hx⟩ * b), hχ'_mul a b]
      have hsucc_le : pref (k + 1) ≤ K_inv := iSup₂_le fun j hj => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact (le_iSup₂_of_le j hlt le_rfl).trans hpref_le
        · have hji : j = i := Fin.ext heq
          rw [hji]; exact hTi_le
      exact ⟨χ', hrel', fun x hx => hsucc_le hx⟩
  have htriv_rel : ∀ χ₀ : TauCeti.irreducibleCharacters ℂ (⊤ : Subgroup G),
      posetCompRel (Gamma_pe G p e) ⟨G_top, χ₀⟩ ⟨G_top, trivialIrredChar ⊤⟩ := by
    intro χ₀
    obtain ⟨χ, hrel, hinv⟩ := hstep χ₀ s le_rfl
    have hprefs : pref s = ⊤ :=
      le_antisymm le_top (hsup ▸ iSup_le fun j => le_iSup₂_of_le j j.isLt le_rfl)
    have hconst : ∀ g : (⊤ : Subgroup G), χ.1 g = χ.1 1 := fun g => by
      have h1 : (⟨g.1, Subgroup.mem_top g.1⟩ : ↥(⊤ : Subgroup G)) * 1 = g :=
        Subtype.ext (mul_one g.1)
      simpa [h1] using hinv g.1 (hprefs.symm ▸ Subgroup.mem_top g.1) 1
    have hcf : irredCharToClassFun χ = χ.1 1 • irredCharToClassFun (trivialIrredChar ⊤) := by
      ext g
      rw [irredCharToClassFun_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
        irredCharToClassFun_apply, trivialIrredChar_apply, mul_one]
      exact hconst g
    have hχeq : χ = trivialIrredChar ⊤ := by
      classical
      obtain ⟨d, hdpos, -, hd⟩ := irredChar_one_eq_nat χ
      have hip : charInnerProd (trivialIrredChar ⊤) (irredCharToClassFun χ) ≠ 0 := by
        rw [hcf, charInnerProd_smul_right, charInnerProd_self, mul_one, hd]
        exact Nat.cast_ne_zero.mpr hdpos.ne'
      rw [charInnerProd_irred_eq_ite] at hip
      split_ifs at hip with heq
      · exact heq.symm
      · exact (hip rfl).elim
    rwa [hχeq] at hrel
  rw [posetConnected_iff]
  refine ⟨⟨⟨G_top, trivialIrredChar ⊤⟩⟩, fun x y => ?_⟩
  obtain ⟨χx, hx⟩ := exists_le_irredChar (le_top : x.subgroup.1 ≤ ⊤) x.char
  obtain ⟨χy, hy⟩ := exists_le_irredChar (le_top : y.subgroup.1 ≤ ⊤) y.char
  exact posetCompRel_trans
    (posetCompRel_trans (posetCompRel_of_le (show x ≤ ⟨G_top, χx⟩ from ⟨le_top, hx⟩))
      (htriv_rel χx))
    (posetCompRel_symm
      (posetCompRel_trans (posetCompRel_of_le (show y ≤ ⟨G_top, χy⟩ from ⟨le_top, hy⟩))
        (htriv_rel χy)))

/-- If `G` is isomorphic to `C_{p^{e+1}} × C_{p^{e+1}}`, then `Γ_{p,e}(G)` is connected. -/
theorem posetConnected_gamma_pe_of_mulEquiv_prod_zmod_pow {G : Type*} [Group G] [Finite G]
    {p e : ℕ} [hp : Fact p.Prime]
    (φ : G ≃* Multiplicative (ZMod (p ^ (e + 1))) × Multiplicative (ZMod (p ^ (e + 1)))) :
    PosetConnected (Gamma_pe G p e) := by
  have : NeZero (p ^ (e + 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  rw [posetConnected_def, card_piZero_gamma_pe_of_mulEquiv φ, ← posetConnected_def]
  let A := Multiplicative (ZMod (p ^ (e + 1)))
  let T : Fin 2 → Subgroup (A × A) :=
    Fin.cases (MonoidHom.inl A A).range (fun _ => (MonoidHom.inr A A).range)
  have hindep : iSupIndep T := by
    intro i
    fin_cases i
    · rw [disjoint_iff, Subgroup.eq_bot_iff_forall]
      rintro ⟨a, b⟩ ⟨⟨x, hx⟩, h1⟩
      have hle : (⨆ (j : Fin 2) (_ : j ≠ 0), T j) ≤ T 1 :=
        iSup₂_le fun j hj => by fin_cases j <;> [exact (hj rfl).elim; exact le_rfl]
      rcases hle h1 with ⟨y, hy⟩
      exact Prod.ext (congrArg Prod.fst hy).symm (congrArg Prod.snd hx).symm
    · rw [disjoint_iff, Subgroup.eq_bot_iff_forall]
      rintro ⟨a, b⟩ ⟨⟨y, hy⟩, h0⟩
      have hle : (⨆ (j : Fin 2) (_ : j ≠ 1), T j) ≤ T 0 :=
        iSup₂_le fun j hj => by fin_cases j <;> [exact le_rfl; exact (hj rfl).elim]
      rcases hle h0 with ⟨x, hx⟩
      exact Prod.ext (congrArg Prod.fst hy).symm (congrArg Prod.snd hx).symm
  have hsup : ⨆ i, T i = ⊤ := eq_top_iff.mpr fun ⟨a, b⟩ _ => by
    have hmul : (a, b) = (a, (1 : A)) * ((1 : A), b) := by ext <;> simp
    rw [hmul]
    exact Subgroup.mul_mem _ (le_iSup T 0 ⟨a, rfl⟩) (le_iSup T 1 ⟨b, rfl⟩)
  have hAcard : Nat.card A = p ^ (e + 1) := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hTcard : ∀ i, Nat.card ↥(T i) = p ^ (e + 1) := fun i => by
    fin_cases i
    · change Nat.card ↥(T 0) = p ^ (e + 1)
      let eqv : A ≃ ↥(T 0) :=
        { toFun := fun a => ⟨(a, 1), ⟨a, rfl⟩⟩
          invFun := fun p => p.1.1
          left_inv := fun _ => rfl
          right_inv := fun ⟨⟨a, b⟩, ⟨x, hx⟩⟩ => Subtype.ext <| by
            have hb : (1 : A) = b := congrArg Prod.snd hx
            exact Prod.ext rfl hb }
      rw [← Nat.card_congr eqv, hAcard]
    · change Nat.card ↥(T 1) = p ^ (e + 1)
      let eqv : A ≃ ↥(T 1) :=
        { toFun := fun b => ⟨(1, b), ⟨b, rfl⟩⟩
          invFun := fun p => p.1.2
          left_inv := fun _ => rfl
          right_inv := fun ⟨⟨a, b⟩, ⟨y, hy⟩⟩ => Subtype.ext <| by
            have ha : (1 : A) = a := congrArg Prod.fst hy
            exact Prod.ext ha rfl }
      rw [← Nat.card_congr eqv, hAcard]
  have hidx : ∀ i, p ^ (e + 1) ≤ (T i).index := fun i => by
    have hmul : Nat.card ↥(T i) * (T i).index = Nat.card (A × A) := Subgroup.card_mul_index (T i)
    rw [hTcard i, Nat.card_prod, hAcard] at hmul
    exact (Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos (e + 1)) hmul).ge
  exact posetConnected_gamma_pe_of_direct_product (s := 2) le_rfl T (fun _ => inferInstance)
    hindep hsup (fun i => IsPGroup.iff_card.mpr ⟨e + 1, hTcard i⟩) hidx

/-- If `G` is an elementary abelian `p`-group of order `p ^ (e + 2)`, then `Γ_{p,e}(G)` is
connected. -/
theorem posetConnected_gamma_pe_of_elemAbelian {G : Type*} [Group G] [Finite G]
    {p e : ℕ} [hp : Fact p.Prime] (φ : G ≃* Multiplicative (Fin (e + 2) → ZMod p)) :
    PosetConnected (Gamma_pe G p e) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  rw [posetConnected_def, card_piZero_gamma_pe_of_mulEquiv φ, ← posetConnected_def]
  let E := Multiplicative (Fin (e + 2) → ZMod p)
  let T : Fin (e + 2) → Subgroup E := fun i =>
    { carrier := {f : E | ∀ j, j ≠ i → Multiplicative.toAdd f j = 0}
      one_mem' := fun _ _ => rfl
      mul_mem' := fun {a b} ha hb j hj => by
        change Multiplicative.toAdd a j + Multiplicative.toAdd b j = 0
        rw [ha j hj, hb j hj, add_zero]
      inv_mem' := fun {a} ha j hj => by
        change -(Multiplicative.toAdd a j) = 0
        rw [ha j hj, neg_zero] }
  have hindep : iSupIndep T := fun i => by
    let K : Subgroup E :=
      { carrier := {f : E | Multiplicative.toAdd f i = 0}
        one_mem' := rfl
        mul_mem' := fun {a b} ha hb => by
          change Multiplicative.toAdd a i + Multiplicative.toAdd b i = 0
          rw [ha, hb, add_zero]
        inv_mem' := fun {a} ha => by
          change -(Multiplicative.toAdd a i) = 0
          rw [ha, neg_zero] }
    have hleK : (⨆ (j : Fin (e + 2)) (_ : j ≠ i), T j) ≤ K :=
      iSup₂_le fun j hj f hf => hf i hj.symm
    rw [disjoint_iff, Subgroup.eq_bot_iff_forall]
    intro f ⟨hfT, hfSup⟩
    apply Multiplicative.toAdd.injective
    ext j
    by_cases hji : j = i
    · rw [hji]; exact hleK hfSup
    · exact hfT j hji
  have hsup : ⨆ i, T i = ⊤ := by
    classical
    rw [eq_top_iff]
    intro f _
    have hprod : f = ∏ i : Fin (e + 2),
        Multiplicative.ofAdd (Pi.single (M := fun _ => ZMod p) i (Multiplicative.toAdd f i)) := by
      apply Multiplicative.toAdd.injective
      ext j
      rw [toAdd_prod]
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hprod]
    exact Subgroup.prod_mem _ fun i _ => le_iSup T i fun j hj => by
      simpa using Pi.single_eq_of_ne (M := fun _ => ZMod p) hj (Multiplicative.toAdd f i)
  have hTcard : ∀ i, Nat.card ↥(T i) = p := fun i => by
    classical
    let eqv : ZMod p ≃ ↥(T i) :=
      { toFun := fun c => ⟨Multiplicative.ofAdd (Pi.single (M := fun _ => ZMod p) i c),
          fun j hj => by simpa using Pi.single_eq_of_ne (M := fun _ => ZMod p) hj c⟩
        invFun := fun f => Multiplicative.toAdd f.1 i
        left_inv := fun c => by simp
        right_inv := fun f => by
          apply Subtype.ext; apply Multiplicative.toAdd.injective; ext j
          by_cases hji : j = i
          · subst hji; simp
          · simp [Pi.single_eq_of_ne hji, f.2 j hji] }
    rw [← Nat.card_congr eqv, Nat.card_zmod]
  have hEcard : Nat.card E = p ^ (e + 2) := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  have hidx : ∀ i, p ^ (e + 1) ≤ (T i).index := fun i => by
    have hmul : Nat.card ↥(T i) * (T i).index = Nat.card E := Subgroup.card_mul_index (T i)
    have hpow : p ^ (e + 2) = p * p ^ (e + 1) := by
      rw [show e + 2 = (e + 1) + 1 from rfl, pow_succ']
    rw [hTcard i, hEcard, hpow] at hmul
    exact (Nat.eq_of_mul_eq_mul_left hp.out.pos hmul).ge
  exact posetConnected_gamma_pe_of_direct_product (s := e + 2) (by omega) T
    (fun _ => inferInstance) hindep hsup
    (fun i => IsPGroup.iff_card.mpr ⟨1, by rw [pow_one, hTcard i]⟩) hidx

end DirectProduct

/-! ### 2. Subgroup Reduction in a Finite `p`-Group -/

section SubgroupReduction

private theorem exists_gammaSubgroupEmbed_top_eq {G : Type*} [Group G] {p e : ℕ}
    {H : Subgroup G} (hHp : IsPGroup p H) (hHlt : p ^ e < Nat.card ↥H)
    (φ : TauCeti.irreducibleCharacters ℂ H) :
    ∃ x : Gamma_pe H p e, gammaSubgroupEmbed H x = ⟨⟨H, hHp, hHlt⟩, φ⟩ := by
  let eTop : (⊤ : Subgroup H) ≃* H := Subgroup.topEquiv
  have htopCard : p ^ e < Nat.card ↥(⊤ : Subgroup H) := by
    rw [Nat.card_congr eTop.toEquiv]; exact hHlt
  let x : Gamma_pe H p e := ⟨⟨⊤, hHp.to_subgroup ⊤, htopCard⟩, transportIrredChar eTop.symm φ⟩
  refine ⟨x, Gamma_pe.ext (Subtype.ext ?_) fun k h hkh => ?_⟩
  · rw [gammaSubgroupEmbed_subgroup_val]
    ext g
    dsimp only [x]
    simp
  · let t : (⊤ : Subgroup H) := ⟨h, Subgroup.mem_top h⟩
    rw [gammaSubgroupEmbed_char_apply H x k t hkh]
    change (transportIrredChar eTop.symm φ).1 t = φ.1 h
    rw [transportIrredChar_apply, MulEquiv.symm_symm]
    rfl

/-- In a finite `p`-group `G` with a subgroup `H ≤ G` of order at least `p ^ (e + 1)`, every
connected component of `Γ_{p,e}(G)` is represented by a pair `(H, φ)` with `φ ∈ Irr(H)`. -/
theorem gamma_pe_piZero_eq_range_of_subgroup {G : Type*} [Group G] [Finite G] {p e : ℕ}
    [hp : Fact p.Prime] (hG : IsPGroup p G) {H : Subgroup G} (hH : p ^ (e + 1) ≤ Nat.card ↥H)
    (C : PosetPiZero (Gamma_pe G p e)) :
    ∃ (hHlt : p ^ e < Nat.card ↥H) (φ : TauCeti.irreducibleCharacters ℂ H),
      C = ⟦⟨⟨H, hG.to_subgroup H, hHlt⟩, φ⟩⟧ := by
  obtain ⟨⟨T, ϕ⟩, rfl⟩ := Quotient.exists_rep C
  have hHlt : p ^ e < Nat.card ↥H :=
    lt_of_lt_of_le (Nat.pow_lt_pow_right hp.out.one_lt (Nat.lt_succ_self e)) hH
  have hGlt : p ^ e < Nat.card ↥(⊤ : Subgroup G) :=
    lt_of_lt_of_le hHlt (Subgroup.card_le_of_le le_top)
  let G_top : S_pe G p e := ⟨⊤, hG.to_subgroup ⊤, hGlt⟩
  let H_s : S_pe G p e := ⟨H, hG.to_subgroup H, hHlt⟩
  obtain ⟨χ, hχ⟩ := exists_le_irredChar (le_top : T.1 ≤ ⊤) ϕ
  obtain ⟨φ, hφ⟩ := exists_irredChar_le (le_top : H ≤ ⊤) χ
  refine ⟨hHlt, φ, posetCompRel_iff_quotient_eq.mp ?_⟩
  exact posetCompRel_trans
    (posetCompRel_of_le (show (⟨T, ϕ⟩ : Gamma_pe G p e) ≤ ⟨G_top, χ⟩ from ⟨le_top, hχ⟩))
    (posetCompRel_symm
      (posetCompRel_of_le (show (⟨H_s, φ⟩ : Gamma_pe G p e) ≤ ⟨G_top, χ⟩ from ⟨le_top, hφ⟩)))

/-- In a finite `p`-group `G` with a subgroup `H ≤ G` of order at least `p ^ (e + 1)`, the number
of connected components satisfies `|π₀ Γ_{p,e}(G)| ≤ |π₀ Γ_{p,e}(H)|`. -/
theorem card_piZero_gamma_pe_le_of_subgroup {G : Type*} [Group G] [Finite G] {p e : ℕ}
    [Fact p.Prime] (hG : IsPGroup p G) {H : Subgroup G} (hH : p ^ (e + 1) ≤ Nat.card ↥H) :
    Nat.card (PosetPiZero (Gamma_pe G p e)) ≤ Nat.card (PosetPiZero (Gamma_pe H p e)) := by
  refine Nat.card_le_card_of_surjective
    (posetPiZeroMap (gammaSubgroupEmbed_monotone H)) fun C => ?_
  obtain ⟨hHlt, φ, rfl⟩ := gamma_pe_piZero_eq_range_of_subgroup hG hH C
  obtain ⟨x, hx⟩ := exists_gammaSubgroupEmbed_top_eq (hG.to_subgroup H) hHlt φ
  exact ⟨⟦x⟧, by rw [posetPiZeroMap_mk, hx]⟩

/-- In a finite `p`-group `G` with a subgroup `H ≤ G` of order at least `p ^ (e + 1)`, if
`Γ_{p,e}(H)` is connected then `Γ_{p,e}(G)` is connected. -/
theorem posetConnected_gamma_pe_of_subgroup_connected {G : Type*} [Group G] [Finite G]
    {p e : ℕ} [hp : Fact p.Prime] (hG : IsPGroup p G) {H : Subgroup G}
    (hH : p ^ (e + 1) ≤ Nat.card ↥H) (hconn : PosetConnected (Gamma_pe H p e)) :
    PosetConnected (Gamma_pe G p e) := by
  rw [posetConnected_def] at hconn ⊢
  have hle : Nat.card (PosetPiZero (Gamma_pe G p e)) ≤ 1 :=
    hconn ▸ card_piZero_gamma_pe_le_of_subgroup hG hH
  have hHlt : p ^ e < Nat.card ↥H :=
    lt_of_lt_of_le (Nat.pow_lt_pow_right hp.out.one_lt (Nat.lt_succ_self e)) hH
  have : Nonempty (PosetPiZero (Gamma_pe G p e)) :=
    ⟨⟦⟨⟨H, hG.to_subgroup H, hHlt⟩, trivialIrredChar H⟩⟧⟩
  have hpos : 0 < Nat.card (PosetPiZero (Gamma_pe G p e)) := Nat.card_pos
  omega

end SubgroupReduction

/-! ### 3. Reduction to Sylow Subgroups (Theorem A) -/

section TheoremA

/-- The subposet `X(P) = {(H, φ) ∈ Γ_{p,e}(G) | H and P are connected in S_{p,e}(G)}`. -/
abbrev gammaSylowFiber {G : Type*} [Group G] {p e : ℕ} (P : Sylow p G) : Type _ :=
  {x : Gamma_pe G p e // ∃ hP : p ^ e < Nat.card ↥P,
    posetCompRel (S_pe G p e) x.subgroup ⟨P.1, P.isPGroup, hP⟩}

private theorem lift_compRel_to_gamma {G : Type*} [Group G] [Finite G] {p e : ℕ}
    {A B : S_pe G p e} (hAB : posetCompRel (S_pe G p e) A B)
    (φA : TauCeti.irreducibleCharacters ℂ A.1) :
    ∃ φB : TauCeti.irreducibleCharacters ℂ B.1,
      posetCompRel (Gamma_pe G p e) ⟨A, φA⟩ ⟨B, φB⟩ := by
  suffices h : (∀ φ : TauCeti.irreducibleCharacters ℂ A.1,
      ∃ ψ : TauCeti.irreducibleCharacters ℂ B.1, posetCompRel (Gamma_pe G p e) ⟨A, φ⟩ ⟨B, ψ⟩) ∧
      (∀ ψ : TauCeti.irreducibleCharacters ℂ B.1,
      ∃ φ : TauCeti.irreducibleCharacters ℂ A.1, posetCompRel (Gamma_pe G p e) ⟨A, φ⟩ ⟨B, ψ⟩) from
    h.1 φA
  refine posetCompRel_ind
    (P := fun X Y =>
      (∀ φ : TauCeti.irreducibleCharacters ℂ X.1,
        ∃ ψ : TauCeti.irreducibleCharacters ℂ Y.1, posetCompRel (Gamma_pe G p e) ⟨X, φ⟩ ⟨Y, ψ⟩) ∧
      (∀ ψ : TauCeti.irreducibleCharacters ℂ Y.1,
        ∃ φ : TauCeti.irreducibleCharacters ℂ X.1, posetCompRel (Gamma_pe G p e) ⟨X, φ⟩ ⟨Y, ψ⟩))
    ?_ ?_ ?_ ?_ hAB
  · intro X Y hXY
    exact ⟨fun φ => let ⟨ψ, hψ⟩ := exists_le_irredChar hXY φ
        ⟨ψ, posetCompRel_of_le (show (⟨X, φ⟩ : Gamma_pe G p e) ≤ ⟨Y, ψ⟩ from ⟨hXY, hψ⟩)⟩,
      fun ψ => let ⟨φ, hφ⟩ := exists_irredChar_le hXY ψ
        ⟨φ, posetCompRel_of_le (show (⟨X, φ⟩ : Gamma_pe G p e) ≤ ⟨Y, ψ⟩ from ⟨hXY, hφ⟩)⟩⟩
  · exact fun _ => ⟨fun φ => ⟨φ, posetCompRel_refl _⟩, fun ψ => ⟨ψ, posetCompRel_refl _⟩⟩
  · exact fun _ _ ⟨hf, hb⟩ => ⟨fun ψ => let ⟨φ, h⟩ := hb ψ; ⟨φ, posetCompRel_symm h⟩,
      fun φ => let ⟨ψ, h⟩ := hf φ; ⟨ψ, posetCompRel_symm h⟩⟩
  · exact fun _ _ _ ⟨hf1, hb1⟩ ⟨hf2, hb2⟩ =>
      ⟨fun φ => let ⟨ψ, h1⟩ := hf1 φ; let ⟨η, h2⟩ := hf2 ψ; ⟨η, posetCompRel_trans h1 h2⟩,
       fun η => let ⟨ψ, h2⟩ := hb2 η; let ⟨φ, h1⟩ := hb1 ψ; ⟨φ, posetCompRel_trans h1 h2⟩⟩

private noncomputable def gammaSylowFiberOrderIso {G : Type*} [Group G] [Finite G] {p e : ℕ}
    (P : Sylow p G) (hP : p ^ e < Nat.card ↥P) (g : G) (C : PosetPiZero (S_pe G p e))
    (hg : S_pe.piZeroConjRight ⟦⟨P.1, P.isPGroup, hP⟩⟧ g = C) :
    gammaSylowFiber (e := e) P ≃o
      {x : Gamma_pe G p e // (⟦gammaProj G p e x⟧ : PosetPiZero (S_pe G p e)) = C} where
  toFun x := ⟨gammaConjOrderIso g x.1, by
    rcases x.2 with ⟨_, hrel⟩
    have hq : (⟦x.1.subgroup⟧ : PosetPiZero (S_pe G p e)) = ⟦⟨P.1, P.isPGroup, hP⟩⟧ :=
      posetCompRel_iff_quotient_eq.mp hrel
    rw [gammaProj_apply, gammaConjOrderIso_subgroup, ← S_pe.piZeroConjRight_mk, hq, hg]⟩
  invFun y := ⟨(gammaConjOrderIso g).symm y.1, ⟨hP, by
    let z := (gammaConjOrderIso g).symm y.1
    have hsub : z.subgroup.conj g = y.1.subgroup := by
      rw [← gammaConjOrderIso_subgroup g z, (gammaConjOrderIso g).apply_symm_apply]
    have h1 : S_pe.piZeroConjRight ⟦z.subgroup⟧ g =
        S_pe.piZeroConjRight ⟦⟨P.1, P.isPGroup, hP⟩⟧ g := by
      rw [S_pe.piZeroConjRight_mk, hsub, hg]
      simpa only [gammaProj_apply] using y.2
    have h2 : (⟦z.subgroup⟧ : PosetPiZero (S_pe G p e)) = ⟦⟨P.1, P.isPGroup, hP⟩⟧ := by
      have h3 := congrArg (fun c => S_pe.piZeroConjRight c g⁻¹) h1
      simpa only [S_pe.piZeroConjRight_mul, mul_inv_cancel, S_pe.piZeroConjRight_one] using h3
    exact posetCompRel_iff_quotient_eq.mpr h2⟩⟩
  left_inv x := Subtype.ext ((gammaConjOrderIso g).left_inv x.1)
  right_inv y := Subtype.ext ((gammaConjOrderIso g).right_inv y.1)
  map_rel_iff' := (gammaConjOrderIso g).map_rel_iff'

/-- The number of connected components of `Γ_{p,e}(G)` satisfies
`|π₀ Γ_{p,e}(G)| = |π₀ X(P)| * |π₀ S_{p,e}(G)| ≤ |π₀ Γ_{p,e}(P)| * |π₀ S_{p,e}(G)|`. -/
theorem theoremA_card_eq_mul_and_le {G : Type*} [Group G] [Finite G] {p e : ℕ}
    [hp : Fact p.Prime] (P : Sylow p G) :
    Nat.card (PosetPiZero (Gamma_pe G p e)) =
      Nat.card (PosetPiZero (gammaSylowFiber (e := e) P)) *
        Nat.card (PosetPiZero (S_pe G p e)) ∧
    Nat.card (PosetPiZero (gammaSylowFiber (e := e) P)) *
      Nat.card (PosetPiZero (S_pe G p e)) ≤
      Nat.card (PosetPiZero (Gamma_pe P p e)) * Nat.card (PosetPiZero (S_pe G p e)) := by
  by_cases hdvd : p ^ (e + 1) ∣ Nat.card G
  · have hPdvd : p ^ (e + 1) ∣ Nat.card ↥P.1 := by
      rw [P.card_eq_multiplicity]
      exact Nat.pow_dvd_pow p ((hp.out.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp hdvd)
    have hP : p ^ e < Nat.card ↥P := (prime_pow_lt_card_iff_dvd P.isPGroup).mpr hPdvd
    let P_s : S_pe G p e := ⟨P.1, P.isPGroup, hP⟩
    have hcard_eq : Nat.card (PosetPiZero (Gamma_pe G p e)) =
        Nat.card (PosetPiZero (gammaSylowFiber (e := e) P)) *
          Nat.card (PosetPiZero (S_pe G p e)) := by
      have : Finite (PosetPiZero (S_pe G p e)) := Quotient.finite _
      let _ := Fintype.ofFinite (PosetPiZero (S_pe G p e))
      rw [piZero_card_eq_sum_fiber (gammaProj_monotone (G := G) (p := p) (e := e))]
      have hconst : ∀ C : PosetPiZero (S_pe G p e),
          Nat.card (PosetPiZero
            {x : Gamma_pe G p e // (⟦gammaProj G p e x⟧ : PosetPiZero (S_pe G p e)) = C}) =
          Nat.card (PosetPiZero (gammaSylowFiber (e := e) P)) := fun C => by
        obtain ⟨g, hg⟩ := S_pe.piZeroConjRight_transitive ⟦P_s⟧ C
        exact Nat.card_congr (posetPiZeroOrderIso (gammaSylowFiberOrderIso P hP g C hg)).symm
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        Nat.card_eq_fintype_card, mul_comm]
    refine ⟨hcard_eq, Nat.mul_le_mul_right _ ?_⟩
    let ι : Gamma_pe P p e → gammaSylowFiber (e := e) P := fun x =>
      ⟨gammaSubgroupEmbed P.1 x, ⟨hP, posetCompRel_of_le (by
        change (gammaSubgroupEmbed P.1 x).subgroup.1 ≤ P.1
        rw [gammaSubgroupEmbed_subgroup_val]
        rintro _ ⟨y, _, rfl⟩; exact y.2)⟩⟩
    have hι : Monotone ι := fun _ _ h => gammaSubgroupEmbed_monotone P.1 h
    refine Nat.card_le_card_of_surjective (posetPiZeroMap hι) fun C => ?_
    obtain ⟨⟨⟨H, ψ⟩, ⟨hP', hHP⟩⟩, rfl⟩ := Quotient.exists_rep C
    obtain ⟨χ, hχrel⟩ := lift_compRel_to_gamma hHP ψ
    obtain ⟨x, hx⟩ := exists_gammaSubgroupEmbed_top_eq P.isPGroup hP χ
    refine ⟨⟦x⟧, ?_⟩
    rw [posetPiZeroMap_mk]
    have hfib : posetCompRel
        {z : Gamma_pe G p e // (⟦gammaProj G p e z⟧ : PosetPiZero (S_pe G p e)) = ⟦P_s⟧}
        ⟨⟨H, ψ⟩, by rw [gammaProj_apply]; exact posetCompRel_iff_quotient_eq.mp hHP⟩
        ⟨⟨P_s, χ⟩, by rw [gammaProj_apply]⟩ :=
      (posetCompRel_fiber_iff (gammaProj_monotone (G := G) (p := p) (e := e)) ⟦P_s⟧ _ _).mpr hχrel
    let f : {z : Gamma_pe G p e // (⟦gammaProj G p e z⟧ : PosetPiZero (S_pe G p e)) = ⟦P_s⟧} →
        gammaSylowFiber (e := e) P := fun z =>
      ⟨z.1, ⟨hP, posetCompRel_iff_quotient_eq.mpr (by simpa only [gammaProj_apply] using z.2)⟩⟩
    have hrel_fib : posetCompRel (gammaSylowFiber (e := e) P)
        ⟨⟨H, ψ⟩, ⟨hP', hHP⟩⟩ ⟨⟨P_s, χ⟩, ⟨hP, posetCompRel_refl P_s⟩⟩ :=
      posetCompRel_ind (P := fun a b => posetCompRel (gammaSylowFiber (e := e) P) (f a) (f b))
        (fun _ _ h => posetCompRel_of_le h) (fun _ => posetCompRel_refl _)
        (fun _ _ ih => posetCompRel_symm ih)
        (fun _ _ _ ih1 ih2 => posetCompRel_trans ih1 ih2) hfib
    have hιx : ι x = ⟨⟨P_s, χ⟩, ⟨hP, posetCompRel_refl P_s⟩⟩ := Subtype.ext hx
    rw [hιx]
    exact posetCompRel_iff_quotient_eq.mp (posetCompRel_symm hrel_fib)
  · have hSempty : IsEmpty (S_pe G p e) := ⟨fun H =>
      hdvd (((prime_pow_lt_card_iff_dvd H.2.1).mp H.2.2).trans
        (Subgroup.card_subgroup_dvd_card H.1))⟩
    have hGempty : IsEmpty (Gamma_pe G p e) := ⟨fun x => hSempty.false x.subgroup⟩
    have hPiS : IsEmpty (PosetPiZero (S_pe G p e)) :=
      ⟨fun C => let ⟨H, _⟩ := Quotient.exists_rep C; hSempty.false H⟩
    have hPiG : IsEmpty (PosetPiZero (Gamma_pe G p e)) :=
      ⟨fun C => let ⟨x, _⟩ := Quotient.exists_rep C; hGempty.false x⟩
    simp [Nat.card_of_isEmpty]

/-- If a Sylow `p`-subgroup `P` of `G` contains a subgroup isomorphic to
`C_{p^{e+1}} × C_{p^{e+1}}` or to an elementary abelian `p`-group of order `p ^ (e + 2)`, then
`Γ_{p,e}(P)` is connected and `|π₀ Γ_{p,e}(G)| = |π₀ S_{p,e}(G)| = |G : Stab_G([P])|`. -/
theorem theoremA_of_subgroup {G : Type*} [Group G] [Finite G] {p e : ℕ} [hp : Fact p.Prime]
    (P : Sylow p G)
    (hsub : (∃ H : Subgroup P,
        Nonempty (H ≃* Multiplicative (ZMod (p ^ (e + 1))) ×
          Multiplicative (ZMod (p ^ (e + 1))))) ∨
      (∃ H : Subgroup P,
        Nonempty (H ≃* Multiplicative (Fin (e + 2) → ZMod p)))) :
    PosetConnected (Gamma_pe P p e) ∧
    Nat.card (PosetPiZero (Gamma_pe G p e)) = Nat.card (PosetPiZero (S_pe G p e)) ∧
    ∃ hP : p ^ e < Nat.card ↥P,
      Nat.card (PosetPiZero (S_pe G p e)) =
        (S_pe.stab (⟦⟨P.1, P.isPGroup, hP⟩⟧ : PosetPiZero (S_pe G p e))).index := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : NeZero (p ^ (e + 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  obtain ⟨H, hHcard, hHconn⟩ : ∃ H : Subgroup P,
      p ^ (e + 1) ≤ Nat.card ↥H ∧ PosetConnected (Gamma_pe H p e) := by
    rcases hsub with ⟨H, ⟨φ⟩⟩ | ⟨H, ⟨φ⟩⟩
    · refine ⟨H, ?_, posetConnected_gamma_pe_of_mulEquiv_prod_zmod_pow φ⟩
      rw [Nat.card_congr φ.toEquiv, Nat.card_prod,
        Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
      exact Nat.le_mul_of_pos_right _ (pow_pos hp.out.pos (e + 1))
    · refine ⟨H, ?_, posetConnected_gamma_pe_of_elemAbelian φ⟩
      rw [Nat.card_congr φ.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_fun,
        Nat.card_zmod, Nat.card_fin]
      exact Nat.pow_le_pow_right hp.out.pos (by omega)
  have hPconn : PosetConnected (Gamma_pe P p e) :=
    posetConnected_gamma_pe_of_subgroup_connected P.isPGroup hHcard hHconn
  have hP : p ^ e < Nat.card ↥P :=
    lt_of_lt_of_le
      (lt_of_lt_of_le (Nat.pow_lt_pow_right hp.out.one_lt (Nat.lt_succ_self e)) hHcard)
      (Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card H))
  obtain ⟨heq, hle⟩ := theoremA_card_eq_mul_and_le (e := e) P
  have hPcard1 : Nat.card (PosetPiZero (Gamma_pe P p e)) = 1 :=
    (posetConnected_def _).mp hPconn
  rw [hPcard1] at hle
  have : Nonempty (PosetPiZero (S_pe G p e)) := ⟨⟦⟨P.1, P.isPGroup, hP⟩⟧⟩
  have hfle : Nat.card (PosetPiZero (gammaSylowFiber (e := e) P)) ≤ 1 :=
    Nat.le_of_mul_le_mul_right hle Nat.card_pos
  have : Nonempty (PosetPiZero (gammaSylowFiber (e := e) P)) :=
    ⟨⟦⟨⟨⟨P.1, P.isPGroup, hP⟩, trivialIrredChar P.1⟩, ⟨hP, posetCompRel_refl _⟩⟩⟧⟩
  have hfpos : 0 < Nat.card (PosetPiZero (gammaSylowFiber (e := e) P)) := Nat.card_pos
  have hfeq : Nat.card (PosetPiZero (gammaSylowFiber (e := e) P)) = 1 := by omega
  rw [hfeq, one_mul] at heq
  exact ⟨hPconn, heq, ⟨hP, S_pe.card_piZero_eq_index_stab ⟦⟨P.1, P.isPGroup, hP⟩⟧⟩⟩

end TheoremA

/-! ### 4. Connected Components of `Γ_p(G)` (Theorem B) -/

section TheoremB

private theorem subgroup_eq_of_le_of_card_eq {G : Type*} [Group G] [Finite G]
    {H K : Subgroup G} (hle : H ≤ K) (hcard : Nat.card ↥H = Nat.card ↥K) : H = K := by
  have hmul : Nat.card ↥(H.subgroupOf K) * (H.subgroupOf K).index = Nat.card ↥K :=
    Subgroup.card_mul_index (H.subgroupOf K)
  have hsub : Nat.card ↥(H.subgroupOf K) = Nat.card ↥H := by
    rw [← Subgroup.card_map_of_injective K.subtype_injective,
      Subgroup.map_subgroupOf_eq_of_le hle]
  rw [hsub, hcard] at hmul
  have htop : H.subgroupOf K = ⊤ := Subgroup.index_eq_one.mp
    (Nat.eq_of_mul_eq_mul_left Nat.card_pos (hmul.trans (mul_one _).symm))
  have hmap : (H.subgroupOf K).map K.subtype = K := by rw [htop]; ext g; simp
  rwa [Subgroup.map_subgroupOf_eq_of_le hle] at hmap

private theorem pow_natCard_eq_one {G : Type*} [Group G] [Finite G] (x : G) :
    x ^ Nat.card G = 1 := by
  let _ := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card, pow_card_eq_one]

private theorem exists_elem_orderOf_prime_of_isPGroup {H : Type*} [Group H] {p : ℕ}
    [hp : Fact p.Prime] (hH : IsPGroup p H) [Nontrivial H] :
    ∃ x : H, orderOf x = p := by
  obtain ⟨g, hg1⟩ := exists_ne (1 : H)
  obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.mp hH g
  have hk0 : k ≠ 0 := fun h0 => hg1 (orderOf_eq_one_iff.mp (by rwa [h0, pow_zero] at hk))
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  refine ⟨g ^ (p ^ m), orderOf_eq_prime ?_ ?_⟩
  · rw [← pow_mul, ← pow_succ, ← hk, pow_orderOf_eq_one]
  · intro hpow
    have hle : p ^ (m + 1) ≤ p ^ m :=
      Nat.le_of_dvd (pow_pos hp.out.pos m) (hk ▸ orderOf_dvd_of_pow_eq_one hpow)
    exact (not_le_of_gt (Nat.pow_lt_pow_right hp.out.one_lt (Nat.lt_succ_self m))) hle

private theorem natCard_zpowers_eq_orderOf {G : Type*} [Group G] [Finite G] (x : G) :
    Nat.card ↥(Subgroup.zpowers x) = orderOf x := by
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite (Subgroup.zpowers x)
  rw [Nat.card_eq_fintype_card]
  convert Fintype.card_zpowers (x := x)

private theorem exists_central_subgroup_card_prime {P : Type*} [Group P] [Finite P] {p : ℕ}
    [Fact p.Prime] (hP : IsPGroup p P) [Nontrivial P] :
    ∃ A : Subgroup P, A ≤ Subgroup.center P ∧ Nat.card ↥A = p := by
  have : Nontrivial (Subgroup.center P) := hP.center_nontrivial
  obtain ⟨z, hz⟩ := exists_elem_orderOf_prime_of_isPGroup (hP.to_subgroup (Subgroup.center P))
  exact ⟨Subgroup.zpowers z.1, Subgroup.zpowers_le.mpr z.2, by
    rw [natCard_zpowers_eq_orderOf, Subgroup.orderOf_coe, hz]⟩

private noncomputable def mulEquivZModOfCardPrime {K : Type*} [Group K] {p : ℕ}
    [Fact p.Prime] (hK : Nat.card K = p) : K ≃* Multiplicative (ZMod p) :=
  let _ : IsCyclic K := isCyclic_of_prime_card hK
  (zmodCyclicMulEquiv (G := K) inferInstance).symm.trans
    (AddEquiv.toMultiplicative (ZMod.ringEquivCongr hK).toAddEquiv)

/-- If a nontrivial finite `p`-group `P` does not have a unique subgroup of order `p`, then `P`
contains a subgroup isomorphic to `C_p × C_p`. -/
theorem exists_mulEquiv_zmod_prod_of_not_unique_order_p {P : Type*} [Group P] [Finite P]
    {p : ℕ} [hp : Fact p.Prime] (hP : IsPGroup p P) [Nontrivial P]
    (hnot : ¬ ∃! H : Subgroup P, Nat.card ↥H = p) :
    ∃ H : Subgroup P, Nonempty (H ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p)) := by
  obtain ⟨A, hAcent, hAcard⟩ := exists_central_subgroup_card_prime hP
  have hBex : ∃ B : Subgroup P, Nat.card ↥B = p ∧ B ≠ A := by
    by_contra hall
    push Not at hall
    exact hnot ⟨A, hAcard, fun B hB => hall B hB⟩
  obtain ⟨B, hBcard, hBne⟩ := hBex
  have hdisj : A ⊓ B = ⊥ := by
    have hdvd : Nat.card ↥(A ⊓ B) ∣ p := by
      rw [← hAcard]
      have hsub : Nat.card ↥((A ⊓ B).subgroupOf A) = Nat.card ↥(A ⊓ B) := by
        rw [← Subgroup.card_map_of_injective A.subtype_injective,
          Subgroup.map_subgroupOf_eq_of_le inf_le_left]
      exact hsub ▸ Subgroup.card_subgroup_dvd_card _
    rcases (Nat.dvd_prime hp.out).mp hdvd with h1 | hp'
    · rw [Subgroup.eq_bot_iff_forall]
      intro x hx
      have : Subsingleton ↥(A ⊓ B) := (Nat.card_eq_one_iff_unique.mp h1).1
      exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : ↥(A ⊓ B)) 1)
    · have hAB : A ≤ B :=
        subgroup_eq_of_le_of_card_eq inf_le_left (hp'.trans hAcard.symm) ▸ inf_le_right
      exact (hBne (subgroup_eq_of_le_of_card_eq hAB (hAcard.trans hBcard.symm)).symm).elim
  have hcomm : ∀ a ∈ A, ∀ b ∈ B, Commute a b := fun a ha b _ =>
    (Subgroup.mem_center_iff.mp (hAcent ha) b).symm
  exact ⟨A ⊔ B, ⟨(internalProdMulEquiv hdisj hcomm).symm.trans
    ((mulEquivZModOfCardPrime hAcard).prodCongr (mulEquivZModOfCardPrime hBcard))⟩⟩

/-- If a nontrivial Sylow `p`-subgroup `P` of `G` does not have a unique subgroup of order `p`,
then `Γ_p(P)` is connected and `|π₀ Γ_p(G)| = |π₀ S_p(G)|`. -/
theorem theoremB_of_not_unique_order_p {G : Type*} [Group G] [Finite G] {p : ℕ}
    [Fact p.Prime] (P : Sylow p G) [Nontrivial P]
    (hnot : ¬ ∃! H : Subgroup P, Nat.card ↥H = p) :
    PosetConnected (Gamma_p P p) ∧
    Nat.card (PosetPiZero (Gamma_p G p)) = Nat.card (PosetPiZero (S_p G p)) := by
  obtain ⟨H, ⟨φ⟩⟩ := exists_mulEquiv_zmod_prod_of_not_unique_order_p P.isPGroup hnot
  let e1 : Multiplicative (ZMod p) ≃* Multiplicative (ZMod (p ^ (0 + 1))) :=
    AddEquiv.toMultiplicative (ZMod.ringEquivCongr (pow_one p).symm).toAddEquiv
  have hA := theoremA_of_subgroup (e := 0) P (Or.inl ⟨H, ⟨φ.trans (e1.prodCongr e1)⟩⟩)
  exact ⟨hA.1, hA.2.1⟩

private theorem conjSubgroup_eq_map {G : Type*} [Group G] (H : Subgroup G) (g : G) :
    conjSubgroup H g = H.map (MulAut.conj g⁻¹).toMonoidHom := by
  ext x
  rw [mem_conjSubgroup, Subgroup.mem_map]
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
  exact ⟨fun hx => ⟨g * x * g⁻¹, hx, by group⟩,
    fun ⟨h, hh, hheq⟩ => by subst hheq; simpa [mul_assoc] using hh⟩

private theorem conjSubgroup_ohm {G : Type*} [Group G] (H : Subgroup G) (p k : ℕ) (g : G) :
    conjSubgroup (H.ohm p k) g = (conjSubgroup H g).ohm p k := by
  rw [conjSubgroup_eq_map, conjSubgroup_eq_map]
  exact Subgroup.map_equiv_ohm (MulAut.conj g⁻¹)

private theorem unique_order_p_props {G : Type*} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]
    {K : Subgroup G} (hKp : IsPGroup p K) (huniq : ∃! U : Subgroup K, Nat.card ↥U = p) :
    Nat.card ↥(K.ohm p 1) = p ∧
    (∀ V : Subgroup G, V ≤ K → Nat.card ↥V = p → V = K.ohm p 1) ∧
    (∀ z ∈ K.ohm p 1, ∀ h ∈ K, Commute z h) := by
  obtain ⟨U₀, hU₀card, hU₀uniq⟩ := huniq
  let U : Subgroup G := U₀.map K.subtype
  have hUK : U ≤ K := by rintro _ ⟨y, _, rfl⟩; exact y.2
  have hUcard : Nat.card ↥U = p := by
    rw [Subgroup.card_map_of_injective K.subtype_injective, hU₀card]
  have hVeq : ∀ V : Subgroup G, V ≤ K → Nat.card ↥V = p → V = U := fun V hVK hVcard => by
    have hsubCard : Nat.card ↥(V.subgroupOf K) = p := by
      rw [← Subgroup.card_map_of_injective K.subtype_injective,
        Subgroup.map_subgroupOf_eq_of_le hVK, hVcard]
    rw [← Subgroup.map_subgroupOf_eq_of_le hVK, hU₀uniq _ hsubCard]
  have hohm : K.ohm p 1 = U := le_antisymm (Subgroup.ohm_le_iff.mpr fun x hxK hxpow => by
    rw [pow_one] at hxpow
    by_cases hx1 : x = 1
    · exact hx1 ▸ U.one_mem
    · rw [← hVeq _ (Subgroup.zpowers_le.mpr hxK)
        (by rw [natCard_zpowers_eq_orderOf, orderOf_eq_prime hxpow hx1])]
      exact Subgroup.mem_zpowers x)
    fun x hxU => Subgroup.mem_ohm_of_pow_eq_one (hUK hxU)
      (by rw [pow_one, ← hUcard]; exact congrArg Subtype.val (pow_natCard_eq_one (⟨x, hxU⟩ : U)))
  have : Nontrivial K := Finite.one_lt_card_iff_nontrivial.mp <|
    lt_of_lt_of_le hp.out.one_lt (hU₀card ▸
      Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card U₀))
  obtain ⟨Z₀, hZ₀cent, hZ₀card⟩ := exists_central_subgroup_card_prime hKp
  have hZ₀eq : Z₀ = U₀ := hU₀uniq Z₀ hZ₀card
  refine ⟨hohm ▸ hUcard, fun V hVK hVcard => (hVeq V hVK hVcard).trans hohm.symm, ?_⟩
  intro z hz h hh
  rcases hohm ▸ hz with ⟨z', hz', rfl⟩
  exact (congrArg Subtype.val (Subgroup.mem_center_iff.mp (hZ₀cent (hZ₀eq ▸ hz')) ⟨h, hh⟩)).symm

private theorem ohm_eq_of_le_unique_order_p {G : Type*} [Group G] [Finite G] {p : ℕ}
    [Fact p.Prime] {H K : Subgroup G} (hHK : H ≤ K) (hHp : IsPGroup p H) (hHlt : 1 < Nat.card ↥H)
    (hKuniq : ∀ V : Subgroup G, V ≤ K → Nat.card ↥V = p → V = K.ohm p 1) :
    H.ohm p 1 = K.ohm p 1 := by
  have : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp hHlt
  obtain ⟨x, hx⟩ := exists_elem_orderOf_prime_of_isPGroup hHp
  let V : Subgroup G := (Subgroup.zpowers x).map H.subtype
  have hVH : V ≤ H := by rintro _ ⟨y, _, rfl⟩; exact y.2
  have hVcard : Nat.card ↥V = p := by
    rw [Subgroup.card_map_of_injective H.subtype_injective, natCard_zpowers_eq_orderOf, hx]
  refine le_antisymm (Subgroup.ohm_mono hHK) ?_
  rw [← hKuniq V (hVH.trans hHK) hVcard]
  exact fun y hyV => Subgroup.mem_ohm_of_pow_eq_one (hVH hyV)
    (by rw [pow_one, ← hVcard]; exact congrArg Subtype.val (pow_natCard_eq_one (⟨y, hyV⟩ : V)))

private theorem existsUnique_order_p_of_mulEquiv {P Q : Type*} [Group P] [Group Q] {p : ℕ}
    (e : P ≃* Q) (huniq : ∃! U : Subgroup P, Nat.card ↥U = p) :
    ∃! V : Subgroup Q, Nat.card ↥V = p := by
  obtain ⟨U, hU, hUuniq⟩ := huniq
  refine ⟨U.map e.toMonoidHom, ?_, fun V hV => ?_⟩
  · dsimp only
    rw [Subgroup.card_map_of_injective e.injective, hU]
  · have hpre : V.map e.symm.toMonoidHom = U :=
      hUuniq _ (by dsimp only; rw [Subgroup.card_map_of_injective e.symm.injective, hV])
    rw [← hpre]; ext x; simp [Subgroup.mem_map]

private theorem sylow_conjSubgroup_exists {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (P Q : Sylow p G) : ∃ g : G, conjSubgroup P.1 g = Q.1 := by
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P Q
  refine ⟨g⁻¹, ?_⟩
  ext x
  rw [mem_conjSubgroup, inv_inv, ← hg, Sylow.coe_subgroup_smul,
    Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, MulAut.conj_inv_apply]

private noncomputable def mulEquivOfConjSubgroup {G : Type*} [Group G] {H K : Subgroup G} {g : G}
    (hg : conjSubgroup H g = K) : H ≃* K :=
  (Subgroup.equivMapOfInjective H (MulAut.conj g⁻¹).toMonoidHom
    (MulAut.conj g⁻¹).injective).trans (MulEquiv.subgroupCongr (conjSubgroup_eq_map H g ▸ hg))

private theorem centralConstituent_eq_of_eq {G : Type*} [Group G] [Finite G]
    {Z₁ Z₂ K H : Subgroup G} (hZeq : Z₁ = Z₂) (hZK : Z₁ ≤ K) (hZ₂H : Z₂ ≤ H) (hKH : K ≤ H)
    (hC₁ : ∀ z ∈ Z₁, ∀ k ∈ K, Commute z k) (hC₂ : ∀ z ∈ Z₂, ∀ h ∈ H, Commute z h)
    {ψ : TauCeti.irreducibleCharacters ℂ K} {φ : TauCeti.irreducibleCharacters ℂ H}
    (hψφ : charInnerProd ψ (restrictIrredChar hKH φ) ≠ 0)
    (a : Z₁) (b : Z₂) (hab : (a : G) = (b : G)) :
    (centralConstituent hZK hC₁ ψ).1 a = (centralConstituent hZ₂H hC₂ φ).1 b := by
  subst hZeq
  have hab' : a = b := Subtype.ext hab
  subst hab'
  exact congrFun (congrArg Subtype.val (centralConstituent_restrict_eq hZK hKH hC₂ hψφ)) a

private theorem centralConstituent_self_eq {G : Type*} [Group G] [Finite G]
    {Z H : Subgroup G} (hZeq : Z = H) (hZH : Z ≤ H) (hC : ∀ z ∈ Z, ∀ h ∈ H, Commute z h)
    (φ : TauCeti.irreducibleCharacters ℂ H) (a : Z) (b : H) (hab : (a : G) = (b : G)) :
    (centralConstituent hZH hC φ).1 a = φ.1 b := by
  subst hZeq
  have hab' : a = b := Subtype.ext hab
  subst hab'
  have hspec : charInnerProd φ (restrictIrredChar (le_rfl : Z ≤ Z) φ) ≠ 0 := by
    have hres : restrictIrredChar (le_rfl : Z ≤ Z) φ = irredCharToClassFun φ := by
      ext x; rw [restrictIrredChar_apply, irredCharToClassFun_apply]
    rw [hres, charInnerProd_self]
    exact one_ne_zero
  exact congrFun (congrArg Subtype.val ((centralConstituent_eq_iff hZH hC φ φ).mpr hspec).symm) a

/-- If a Sylow `p`-subgroup `P` of `G` has a unique subgroup of order `p`, then `Γ_p(G)` has
exactly `p * |G : N_G(Ω_1(P))|` connected components. -/
theorem theoremB_card_of_unique_order_p {G : Type*} [Group G] [Finite G] {p : ℕ}
    [hp : Fact p.Prime] (P : Sylow p G) (huniq : ∃! H : Subgroup P, Nat.card ↥H = p) :
    Nat.card (PosetPiZero (Gamma_p G p)) =
      p * (Subgroup.normalizer (((P.1 : Subgroup G).ohm p 1 : Subgroup G) : Set G)).index := by
  let X₁ : Subgroup G := P.1.ohm p 1
  obtain ⟨hX₁card, _, _⟩ := unique_order_p_props P.isPGroup huniq
  have hSp_props : ∀ H : S_p G p,
      Nat.card ↥(H.1.ohm p 1) = p ∧
      (∀ z ∈ H.1.ohm p 1, ∀ h ∈ H.1, Commute z h) ∧
      (∀ T : S_p G p, T.1 ≤ H.1 → T.1.ohm p 1 = H.1.ohm p 1) := fun H => by
    obtain ⟨Q, hHQ⟩ := H.2.1.exists_le_sylow
    obtain ⟨g, hg⟩ := sylow_conjSubgroup_exists P Q
    obtain ⟨hQcard, hQuniq', hQcent⟩ := unique_order_p_props Q.isPGroup
      (existsUnique_order_p_of_mulEquiv (mulEquivOfConjSubgroup hg) huniq)
    have hHohm : H.1.ohm p 1 = Q.1.ohm p 1 :=
      ohm_eq_of_le_unique_order_p hHQ H.2.1 (by simpa using H.2.2) hQuniq'
    exact ⟨hHohm ▸ hQcard, fun z hz h hh => hQcent z (hHohm ▸ hz) h (hHQ hh), fun T hTH =>
      (ohm_eq_of_le_unique_order_p (hTH.trans hHQ) T.2.1 (by simpa using T.2.2) hQuniq').trans
        hHohm.symm⟩
  let S_ord := {X : Subgroup G // Nat.card ↥X = p}
  have hS_trans : ∀ X : S_ord, ∃ g : G, conjSubgroup X₁ g = X.1 := fun ⟨X, hX⟩ => by
    obtain ⟨Q, hXQ⟩ := (IsPGroup.iff_card.mpr ⟨1, by rw [pow_one, hX]⟩).exists_le_sylow
    obtain ⟨g, hg⟩ := sylow_conjSubgroup_exists P Q
    obtain ⟨_, hQuniq', _⟩ := unique_order_p_props Q.isPGroup
      (existsUnique_order_p_of_mulEquiv (mulEquivOfConjSubgroup hg) huniq)
    exact ⟨g, by rw [conjSubgroup_ohm, hg]; exact (hQuniq' X hXQ hX).symm⟩
  let eCoset : G ⧸ Subgroup.normalizer (X₁ : Set G) ≃ S_ord :=
    Equiv.ofBijective
      (fun q => Quotient.liftOn' q
        (fun g : G => (⟨conjSubgroup X₁ g⁻¹, by rw [natCard_conjSubgroup, hX₁card]⟩ : S_ord))
        fun g₁ g₂ h => Subtype.ext <| by
          have hinv : g₂⁻¹ * g₁ ∈ Subgroup.normalizer (X₁ : Set G) := by
            simpa [mul_inv_rev] using
              (Subgroup.normalizer (X₁ : Set G)).inv_mem (QuotientGroup.leftRel_apply.mp h)
          calc conjSubgroup X₁ g₁⁻¹
              = conjSubgroup (conjSubgroup X₁ (g₂⁻¹ * g₁)) g₁⁻¹ := by
                rw [mem_normalizer_iff_conjSubgroup_eq.mp hinv]
            _ = conjSubgroup X₁ (g₂⁻¹ * g₁ * g₁⁻¹) := conjSubgroup_mul _ _ _
            _ = conjSubgroup X₁ g₂⁻¹ := by rw [mul_inv_cancel_right])
      ⟨by
          intro q₁ q₂ hq
          induction q₁ using Quotient.inductionOn' with | h g₁ =>
          induction q₂ using Quotient.inductionOn' with | h g₂ =>
          have hsub : conjSubgroup X₁ g₁⁻¹ = conjSubgroup X₁ g₂⁻¹ := congrArg Subtype.val hq
          apply QuotientGroup.eq.mpr
          rw [mem_normalizer_iff_conjSubgroup_eq]
          calc conjSubgroup X₁ (g₁⁻¹ * g₂)
              = conjSubgroup (conjSubgroup X₁ g₁⁻¹) g₂ := (conjSubgroup_mul _ _ _).symm
            _ = conjSubgroup (conjSubgroup X₁ g₂⁻¹) g₂ := by rw [hsub]
            _ = conjSubgroup X₁ (g₂⁻¹ * g₂) := conjSubgroup_mul _ _ _
            _ = X₁ := by rw [inv_mul_cancel, conjSubgroup_one],
        fun X => let ⟨g, hg⟩ := hS_trans X; ⟨(g⁻¹ : G), Subtype.ext (by
          change conjSubgroup X₁ g⁻¹⁻¹ = X.1; rw [inv_inv, hg])⟩⟩
  let X_sub := {x : Gamma_p G p // Nat.card ↥x.subgroup.1 = p}
  have hX_disc : ∀ a b : X_sub, a ≤ b → a = b := by
    rintro ⟨⟨Ha, φa⟩, ha⟩ ⟨⟨Hb, φb⟩, hb⟩ ⟨hle, hne⟩
    apply Subtype.ext
    have hsub : Ha = Hb := Subtype.ext (subgroup_eq_of_le_of_card_eq hle (ha.trans hb.symm))
    subst hsub
    have hres : restrictIrredChar hle φb = irredCharToClassFun φb := by
      ext x; rw [restrictIrredChar_apply, irredCharToClassFun_apply]
    classical
    rw [hres, charInnerProd_irred_eq_ite] at hne
    split_ifs at hne with heq
    · subst heq; rfl
    · exact (hne rfl).elim
  let eSigma : X_sub ≃ Σ X : S_ord, TauCeti.irreducibleCharacters ℂ X.1 :=
    { toFun := fun x => ⟨⟨x.1.subgroup.1, x.2⟩, x.1.char⟩
      invFun := fun s => ⟨⟨⟨s.1.1, IsPGroup.iff_card.mpr ⟨1, by rw [pow_one, s.1.2]⟩,
        by rw [pow_zero, s.1.2]; exact hp.out.one_lt⟩, s.2⟩, s.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hX_card : Nat.card X_sub = p * Nat.card S_ord := by
    let _ := Fintype.ofFinite S_ord
    rw [Nat.card_congr eSigma, Nat.card_sigma]
    have hfiber : ∀ X : S_ord, Nat.card (TauCeti.irreducibleCharacters ℂ X.1) = p := fun X => by
      have : IsCyclic X.1 := isCyclic_of_prime_card X.2
      have : IsMulCommutative X.1 := ⟨⟨fun a b => (IsCyclic.commGroup (α := X.1)).mul_comm a b⟩⟩
      rw [card_irreducibleCharacters_of_isMulCommutative X.1, X.2]
    simp_rw [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Nat.card_eq_fintype_card, mul_comm]
  let gFun : Gamma_p G p → X_sub := fun x =>
    let hZp := hSp_props x.subgroup
    ⟨⟨⟨x.subgroup.1.ohm p 1, IsPGroup.iff_card.mpr ⟨1, by rw [pow_one, hZp.1]⟩,
        lt_of_lt_of_eq (by simpa using hp.out.one_lt) hZp.1.symm⟩,
      centralConstituent Subgroup.ohm_le_self hZp.2.1 x.char⟩, hZp.1⟩
  let gMap : Gamma_p G p →o X_sub :=
    ⟨gFun, fun x y ⟨hle, hne⟩ => by
      have heq : x.subgroup.1.ohm p 1 = y.subgroup.1.ohm p 1 :=
        (hSp_props y.subgroup).2.2 x.subgroup hle
      exact (Subtype.ext <| Gamma_pe.ext (Subtype.ext heq) fun a b hab =>
        centralConstituent_eq_of_eq heq Subgroup.ohm_le_self Subgroup.ohm_le_self hle
          (hSp_props x.subgroup).2.1 (hSp_props y.subgroup).2.1 hne a b hab).le⟩
  let iMap : X_sub →o Gamma_p G p := ⟨Subtype.val, fun _ _ h => h⟩
  have hgi : gMap.comp iMap = OrderHom.id := by
    ext x
    have hZeq : x.1.subgroup.1.ohm p 1 = x.1.subgroup.1 :=
      subgroup_eq_of_le_of_card_eq Subgroup.ohm_le_self
        ((hSp_props x.1.subgroup).1.trans x.2.symm)
    exact Gamma_pe.ext (Subtype.ext hZeq) fun a b hab =>
      centralConstituent_self_eq hZeq Subgroup.ohm_le_self (hSp_props x.1.subgroup).2.1
        x.1.char a b hab
  have hig : iMap.comp gMap ≤ OrderHom.id := fun x =>
    ⟨Subgroup.ohm_le_self, centralConstituent_spec Subgroup.ohm_le_self
      (hSp_props x.subgroup).2.1 x.char⟩
  let eHom : PosetHomotopyEquiv (Gamma_p G p) X_sub :=
    ⟨gMap, iMap, PosetHomotopic.of_le hig, by rw [hgi]; exact PosetHomotopic.refl _⟩
  rw [eHom.card_piZero_eq, card_posetPiZero_of_discrete hX_disc, hX_card,
    Subgroup.index_eq_card, Nat.card_congr eCoset.symm]

/-- For a finite group `G` and Sylow `p`-subgroup `P`, `Γ_p(G)` is disconnected if and only if
either `P` has a unique subgroup of order `p` or `G` has a strongly `p`-embedded subgroup. -/
theorem theoremB_disconnected_iff {G : Type*} [Group G] [Finite G] {p : ℕ}
    [hp : Fact p.Prime] (P : Sylow p G) :
    PosetDisconnected (Gamma_p G p) ↔
      (∃! H : Subgroup P, Nat.card ↥H = p) ∨
      ∃ M : Subgroup G, IsStronglyPEmbedded G p 1 M := by
  by_cases hnt : Nontrivial P
  · by_cases huniq : ∃! H : Subgroup P, Nat.card ↥H = p
    · refine ⟨fun _ => Or.inl huniq, fun _ => ?_⟩
      rw [posetDisconnected_def, theoremB_card_of_unique_order_p P huniq]
      have hidx : 0 < (Subgroup.normalizer
          (((P.1 : Subgroup G).ohm p 1 : Subgroup G) : Set G)).index :=
        Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
      have hp1 : 1 < p := hp.out.one_lt
      nlinarith
    · rw [posetDisconnected_def, (theoremB_of_not_unique_order_p P huniq).2,
        ← posetDisconnected_def, sPe_disconnected_iff_exists_stronglyPEmbedded (e := 0)]
      exact ⟨Or.inr, fun h => h.resolve_left huniq⟩
  · have : Subsingleton P.1 := not_nontrivial_iff_subsingleton.mp hnt
    have hPcard : Nat.card ↥P.1 = 1 := Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨1⟩⟩
    have hnotdvd : ¬ (p ∣ Nat.card G) := fun hdvd => by
      have hPdvd : p ∣ Nat.card ↥P.1 := by
        have h1 : p ^ 1 ∣ p ^ (Nat.card G).factorization p := Nat.pow_dvd_pow p
          ((hp.out.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp (by rwa [pow_one]))
        rw [P.card_eq_multiplicity]
        rwa [pow_one] at h1
      exact hp.out.not_dvd_one (hPcard ▸ hPdvd)
    constructor
    · intro hdisc
      have hSempty : IsEmpty (S_p G p) := ⟨fun H =>
        hnotdvd ((pow_one p ▸ (prime_pow_lt_card_iff_dvd H.2.1).mp H.2.2).trans
          (Subgroup.card_subgroup_dvd_card H.1))⟩
      have hPiG : IsEmpty (PosetPiZero (Gamma_p G p)) :=
        ⟨fun C => let ⟨x, _⟩ := Quotient.exists_rep C; hSempty.false x.subgroup⟩
      rw [posetDisconnected_def, Nat.card_of_isEmpty] at hdisc
      exact (Nat.not_lt_zero 1 hdisc).elim
    · rintro (⟨H, hH, _⟩ | ⟨M, hM⟩)
      · have hle : Nat.card ↥H ≤ 1 := hPcard ▸
          Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card H)
        exact (not_le_of_gt hp.out.one_lt (hH ▸ hle)).elim
      · exact (hnotdvd ((pow_one p ▸ (isStronglyPEmbedded_iff.mp hM).2.1).trans
          (Subgroup.card_subgroup_dvd_card M))).elim

end TheoremB

end Papers.arxiv_2512_22410
