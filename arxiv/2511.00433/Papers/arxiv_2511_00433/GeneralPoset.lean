module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sachin Ballal, Tushar Halder, "On Posets of
   Classes of Automorphic Subgroups of Finite Groups", arXiv:2511.00433,
   https://arxiv.org/abs/2511.00433. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_00433.Defs
public import PaperLib.GroupTheory.SpecificGroups.Quaternion
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Subgroups
public import Mathlib.GroupTheory.SpecificGroups.KleinFour

/-!
# General Poset Properties, Small Examples, and Birkhoff's $M_3$–$N_5$ Theorem

This module establishes the foundational order-theoretic properties of $\mathrm{AutCl}(G)$ for
finite groups $G$, computes $\mathrm{AutCl}(G)$ for cyclic groups, $\mathbb{Z}_n$,
$\mathbb{Z}_2 \times \mathbb{Z}_2$, and $Q_8$, proves the complementation transfer theorem
(Theorem 2.2) and its failure on $\mathbb{Z}_2 \times \mathbb{Z}_2$ (Remark 3), and packages
Birkhoff's $M_3$–$N_5$ characterization of distributive lattices (Theorem 2.6).
-/

@[expose] public section

namespace Papers.arxiv_2511_00433

/-! ### 1. General Order-Theoretic Lemmas on $\mathrm{AutCl}(G)$ -/

section GeneralAutCl

variable {G : Type*} [Group G]

/-- Representative characterization of $[H] \lesssim [K]$ in $\mathrm{AutCl}(G)$. -/
theorem AutCl.mk_le_mk_iff_exists_mem [Finite G] {H K : Subgroup G} :
    AutCl.mk H ≤ AutCl.mk K ↔
      ∃ (H₁ K₁ : Subgroup G) (f : MulAut G),
        AutRel H₁ H ∧ AutRel K₁ K ∧ H₁.map f.toMonoidHom ≤ K₁ := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨H, K, f, autRel_refl H, autRel_refl K, hf⟩
  · rintro ⟨H₁, K₁, f, hH, hK, hf⟩
    rw [← AutCl.mk_eq_mk_iff.mpr hH, ← AutCl.mk_eq_mk_iff.mpr hK]
    exact ⟨f, hf⟩

/-- Monotonicity of `AutCl.natCard` with respect to `≤` on `AutCl G`. -/
theorem AutCl.natCard_le_of_le [Finite G] {x y : AutCl G} (hxy : x ≤ y) :
    AutCl.natCard x ≤ AutCl.natCard y := by
  induction x using Quotient.inductionOn with
  | h H =>
    induction y using Quotient.inductionOn with
    | h K =>
      change AutCl.natCard (AutCl.mk H) ≤ AutCl.natCard (AutCl.mk K)
      rcases hxy with ⟨f, hf⟩
      rw [AutCl.natCard_mk, AutCl.natCard_mk, Nat.card_congr (f.subgroupMap H).toEquiv]
      exact Subgroup.card_le_of_le hf

/-- Two comparable classes of equal subgroup order are equal. -/
theorem AutCl.eq_of_le_of_natCard_eq [Finite G] {x y : AutCl G} (hxy : x ≤ y)
    (hcard : AutCl.natCard x = AutCl.natCard y) : x = y := by
  induction x using Quotient.inductionOn with
  | h H =>
    induction y using Quotient.inductionOn with
    | h K =>
      change AutCl.natCard (AutCl.mk H) = AutCl.natCard (AutCl.mk K) at hcard
      rcases hxy with ⟨f, hf⟩
      apply Quotient.sound
      exact ⟨f, Subgroup.eq_of_le_of_card_ge hf
        (le_of_eq (hcard.symm.trans (Nat.card_congr (f.subgroupMap H).toEquiv)))⟩

/-- A group isomorphism $e : G \simeq^* G'$ induces an order isomorphism
$\mathrm{AutCl}(G) \simeq_o \mathrm{AutCl}(G')$. -/
def AutCl.orderIsoOfMulEquiv {G' : Type*} [Group G'] [Finite G] [Finite G']
    (e : G ≃* G') : AutCl G ≃o AutCl G' where
  toFun := Quotient.map (fun H : Subgroup G ↦ H.map e.toMonoidHom) fun H K ⟨f, hf⟩ ↦ by
    refine ⟨e.symm.trans (f.trans e), ?_⟩
    subst hf; ext y; simp [Subgroup.mem_map]
  invFun := Quotient.map (fun H : Subgroup G' ↦ H.map e.symm.toMonoidHom) fun H K ⟨f, hf⟩ ↦ by
    refine ⟨e.trans (f.trans e.symm), ?_⟩
    subst hf; ext x; simp [Subgroup.mem_map]
  left_inv x := Quotient.inductionOn x fun _ ↦ Quotient.sound ⟨1, by ext g; simp⟩
  right_inv y := Quotient.inductionOn y fun _ ↦ Quotient.sound ⟨1, by ext g; simp⟩
  map_rel_iff' {x y} := Quotient.inductionOn₂ x y fun H K ↦ by
    constructor
    · rintro ⟨f, hf⟩
      refine ⟨e.trans (f.trans e.symm), fun z hz ↦ ?_⟩
      rcases Subgroup.mem_map.mp hz with ⟨h, hh, rfl⟩
      have hmem : f (e h) ∈ K.map e.toMonoidHom := hf (Subgroup.mem_map.mpr ⟨e h,
        Subgroup.mem_map.mpr ⟨h, hh, rfl⟩, rfl⟩)
      rcases Subgroup.mem_map.mp hmem with ⟨k, hk, hkeq⟩
      have : e.symm (f (e h)) = k := e.symm_apply_eq.mpr hkeq.symm
      simpa [this] using hk
    · rintro ⟨f, hf⟩
      refine ⟨e.symm.trans (f.trans e), fun z hz ↦ ?_⟩
      rcases Subgroup.mem_map.mp hz with ⟨y, hy, rfl⟩
      rcases Subgroup.mem_map.mp hy with ⟨h, hh, rfl⟩
      exact Subgroup.mem_map.mpr ⟨f h, hf (Subgroup.mem_map.mpr ⟨h, hh, rfl⟩), by simp⟩

end GeneralAutCl

/-- Transport a `Lattice` structure backward along an order isomorphism `e : α ≃o β` while
preserving `PartialOrder α` definitionally. -/
@[instance_reducible]
def latticeOfOrderIso {α β : Type*} [PartialOrder α] [Lattice β] (e : α ≃o β) : Lattice α where
  sup x y := e.symm (e x ⊔ e y)
  le_sup_left x y := e.map_rel_iff.mp (by simp)
  le_sup_right x y := e.map_rel_iff.mp (by simp)
  sup_le x y z hxz hyz :=
    e.map_rel_iff.mp (by simpa using sup_le (e.monotone hxz) (e.monotone hyz))
  inf x y := e.symm (e x ⊓ e y)
  inf_le_left x y := e.map_rel_iff.mp (by simp)
  inf_le_right x y := e.map_rel_iff.mp (by simp)
  le_inf x y z hxy hxz :=
    e.map_rel_iff.mp (by simpa using le_inf (e.monotone hxy) (e.monotone hxz))

/-- Componentwise product of two order isomorphisms. -/
def orderIsoProdCongr {α₁ β₁ α₂ β₂ : Type*} [LE α₁] [LE β₁] [LE α₂] [LE β₂]
    (e₁ : α₁ ≃o β₁) (e₂ : α₂ ≃o β₂) : α₁ × α₂ ≃o β₁ × β₂ where
  toEquiv := Equiv.prodCongr e₁.toEquiv e₂.toEquiv
  map_rel_iff' := by
    rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    exact and_congr e₁.map_rel_iff' e₂.map_rel_iff'

/-! ### 2. Section 2 Examples 1 and 2 -/

section Examples

/-- For any finite cyclic group $G$, $H \mapsto [H]$ is an order isomorphism
$L(G) \simeq_o \mathrm{AutCl}(G)$. -/
def AutCl.cyclicOrderIso {G : Type*} [Group G] [Finite G] [IsCyclic G] :
    Subgroup G ≃o AutCl G where
  toFun := AutCl.mk
  invFun := Quotient.lift id fun H K ⟨f, hf⟩ ↦ by
    subst hf
    exact IsCyclic.subgroup_eq_iff_card_eq.mpr (Nat.card_congr (f.subgroupMap H).toEquiv)
  left_inv _ := rfl
  right_inv x := Quotient.inductionOn x fun _ ↦ rfl
  map_rel_iff' {H K} := by
    constructor
    · rintro ⟨f, hf⟩
      have hmap : H.map f.toMonoidHom = H :=
        (IsCyclic.subgroup_eq_iff_card_eq.mpr (Nat.card_congr (f.subgroupMap H).toEquiv)).symm
      rwa [hmap] at hf
    · intro hle
      exact ⟨1, by change H.map (MonoidHom.id G) ≤ K; rw [Subgroup.map_id]; exact hle⟩

/-- **Example 1**: For $n \ge 1$ (`[NeZero n]`), the map $H \mapsto [H]$ is an order isomorphism
$L(\mathbb{Z}_n) \simeq_o \mathrm{AutCl}(\mathbb{Z}_n)$. -/
def AutCl.zmodOrderIso (n : ℕ) [NeZero n] :
    Subgroup (Multiplicative (ZMod n)) ≃o AutCl (Multiplicative (ZMod n)) :=
  AutCl.cyclicOrderIso

/-- Induced lattice structure on $\mathrm{AutCl}(\mathbb{Z}_n)$ via `AutCl.zmodOrderIso`. -/
@[instance_reducible]
def AutCl.zmodLattice (n : ℕ) [NeZero n] :
    Lattice (AutCl (Multiplicative (ZMod n))) :=
  latticeOfOrderIso (AutCl.zmodOrderIso n).symm

/-- `AutCl.zmodLattice n` extends `AutCl.instPartialOrder`. -/
theorem AutCl.zmodLattice_toPartialOrder (n : ℕ) [NeZero n] :
    (AutCl.zmodLattice n).toPartialOrder = AutCl.instPartialOrder := rfl

/-- On $\mathbb{Z}_n$, `AutCl.mk` preserves subgroup joins under `AutCl.zmodLattice n`. -/
theorem AutCl.zmod_mk_sup (n : ℕ) [NeZero n]
    (H K : Subgroup (Multiplicative (ZMod n))) :
    let _ : Lattice (AutCl (Multiplicative (ZMod n))) := AutCl.zmodLattice n
    AutCl.mk (H ⊔ K) = AutCl.mk H ⊔ AutCl.mk K :=
  rfl

/-- On $\mathbb{Z}_n$, `AutCl.mk` preserves subgroup meets under `AutCl.zmodLattice n`. -/
theorem AutCl.zmod_mk_inf (n : ℕ) [NeZero n]
    (H K : Subgroup (Multiplicative (ZMod n))) :
    let _ : Lattice (AutCl (Multiplicative (ZMod n))) := AutCl.zmodLattice n
    AutCl.mk (H ⊓ K) = AutCl.mk H ⊓ AutCl.mk K :=
  rfl

/-- **Example 2(a)**: $\mathrm{AutCl}(\mathbb{Z}_2 \times \mathbb{Z}_2) \simeq_o C_3$ (`Fin 3`). -/
noncomputable def AutCl.kleinFourOrderIsoFinThree :
    AutCl (Multiplicative (ZMod 2 × ZMod 2)) ≃o Fin 3 := by
  let K4 := Multiplicative (ZMod 2 × ZMod 2)
  have hcardK4 : Nat.card K4 = 4 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod]
  let e10 : K4 := Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2)
  let toFin : AutCl K4 → Fin 3 := fun x ↦
    if AutCl.natCard x ≤ 1 then 0 else if AutCl.natCard x ≤ 2 then 1 else 2
  let invFin : Fin 3 → AutCl K4
    | 0 => AutCl.mk ⊥ | 1 => AutCl.mk (Subgroup.zpowers e10) | 2 => AutCl.mk ⊤
  have h10_ord : orderOf e10 = 2 := by
    rw [orderOf_eq_iff (by decide)]
    refine ⟨by decide, fun m hm _ ↦ ?_⟩; interval_cases m; decide
  have hinv_card : ∀ i : Fin 3,
      AutCl.natCard (invFin i) = if i = 0 then 1 else if i = 1 then 2 else 4 := by
    intro i; fin_cases i <;> dsimp [invFin]
    · rw [Subgroup.card_bot]
    · rw [Nat.card_zpowers, h10_ord]
    · rw [Subgroup.card_top, hcardK4]
  have hdvd_four : ∀ H : Subgroup K4, Nat.card H = 1 ∨ Nat.card H = 2 ∨ Nat.card H = 4 := by
    intro H
    have hdvd : Nat.card H ∣ 4 := hcardK4 ▸ Subgroup.card_subgroup_dvd_card H
    have hpos : 0 < Nat.card H := Nat.card_pos
    have hle : Nat.card H ≤ 4 := Nat.le_of_dvd (by decide) hdvd
    interval_cases h : Nat.card H <;> simp_all
  let mkAut (φ : ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2) (hinv : ∀ u, φ (φ u) = u)
      (hadd : ∀ u v, φ (u + v) = φ u + φ v) : MulAut K4 :=
    { toFun := fun x ↦ Multiplicative.ofAdd (φ (Multiplicative.toAdd x))
      invFun := fun x ↦ Multiplicative.ofAdd (φ (Multiplicative.toAdd x))
      left_inv := fun x ↦ by
        obtain ⟨u, rfl⟩ := Multiplicative.ofAdd.surjective x; exact congrArg _ (hinv u)
      right_inv := fun x ↦ by
        obtain ⟨u, rfl⟩ := Multiplicative.ofAdd.surjective x; exact congrArg _ (hinv u)
      map_mul' := fun x y ↦ by
        obtain ⟨u, rfl⟩ := Multiplicative.ofAdd.surjective x
        obtain ⟨v, rfl⟩ := Multiplicative.ofAdd.surjective y; exact congrArg _ (hadd u v) }
  have hex_aut_of_ne_one : ∀ g : K4, g ≠ 1 → ∃ f : MulAut K4, f e10 = g := by
    intro g hg
    obtain ⟨⟨a, b⟩, rfl⟩ := Multiplicative.ofAdd.surjective g
    fin_cases a <;> fin_cases b
    · exact absurd rfl hg
    · exact ⟨mkAut (fun u ↦ (u.2, u.1)) (fun _ ↦ rfl) (fun _ _ ↦ rfl), rfl⟩
    · exact ⟨1, rfl⟩
    · refine ⟨mkAut (fun u ↦ (u.1, u.1 + u.2))
        (fun u ↦ Prod.ext rfl (by dsimp; rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]))
        (fun u v ↦ Prod.ext rfl (by dsimp; ac_rfl)), rfl⟩
  have htrans_two : ∀ H : Subgroup K4, Nat.card H = 2 → AutRel (Subgroup.zpowers e10) H := by
    intro H hH
    have hcyc : IsCyclic H := @isCyclic_of_prime_card H _ 2 ⟨Nat.prime_two⟩ hH
    obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcyc
    have ho : orderOf (g : K4) = 2 := by
      rw [Subgroup.orderOf_coe, ← Nat.card_zpowers, hg, Subgroup.card_top, hH]
    have hg_ne : (g : K4) ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at ho; omega
    obtain ⟨f, hf⟩ := hex_aut_of_ne_one (g : K4) hg_ne
    have hHeq : H = Subgroup.zpowers (g : K4) := by
      have hmap := congrArg (Subgroup.map H.subtype) hg
      rw [MonoidHom.map_zpowers] at hmap
      ext z; simpa using (SetLike.ext_iff.mp hmap z).symm
    refine ⟨f, ?_⟩
    rw [hHeq, MonoidHom.map_zpowers]; dsimp [MulEquiv.toMonoidHom]; rw [hf]
  have hleft : Function.LeftInverse invFin toFin := by
    intro x; induction x using Quotient.inductionOn with
    | h H =>
      change invFin (toFin (AutCl.mk H)) = AutCl.mk H
      rcases hdvd_four H with h1 | h2 | h4
      · have hto : toFin (AutCl.mk H) = 0 := by simp [toFin, h1]
        rw [hto]; dsimp [invFin]; rw [Subgroup.card_eq_one.mp h1]
      · have hto : toFin (AutCl.mk H) = 1 := by simp [toFin, h2]
        rw [hto]; dsimp [invFin]; exact AutCl.mk_eq_mk_iff.mpr (htrans_two H h2)
      · have hto : toFin (AutCl.mk H) = 2 := by simp [toFin, h4]
        rw [hto]; dsimp [invFin]; rw [Subgroup.eq_top_of_card_eq H (h4.trans hcardK4.symm)]
  have hright : Function.RightInverse invFin toFin :=
    fun i ↦ by fin_cases i <;> simp [toFin, hinv_card]
  have hmono_inv : Monotone invFin := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [invFin]
  refine { toEquiv := ⟨toFin, invFin, hleft, hright⟩, map_rel_iff' := ?_ }
  intro x y; constructor
  · intro hxy; have hle : invFin (toFin x) ≤ invFin (toFin y) := hmono_inv hxy
    rwa [hleft x, hleft y] at hle
  · intro hxy; have hcard := AutCl.natCard_le_of_le hxy; dsimp [toFin]; split_ifs <;> omega

/-- For any Klein four-group $G$, $\mathrm{AutCl}(G)$ is order-isomorphic to $C_3$ (`Fin 3`). -/
theorem AutCl.isKleinFour_nonempty_orderIsoFinThree {G : Type*} [Group G] [Finite G]
    [IsKleinFour G] : Nonempty (AutCl G ≃o Fin 3) := by
  obtain ⟨e⟩ :=
    IsKleinFour.nonempty_mulEquiv (G₁ := G) (G₂ := Multiplicative (ZMod 2 × ZMod 2))
  exact ⟨(AutCl.orderIsoOfMulEquiv e).trans AutCl.kleinFourOrderIsoFinThree⟩

/-- **Example 2(b)**: $\mathrm{AutCl}(Q_8) \simeq_o C_4$ (`Fin 4`). -/
noncomputable def AutCl.quaternionEightOrderIsoFinFour :
    AutCl (QuaternionGroup 2) ≃o Fin 4 := by
  have hcardQ8 : Nat.card (QuaternionGroup 2) = 8 := by rw [QuaternionGroup.nat_card]
  have ha1_ord : orderOf (QuaternionGroup.a (1 : ZMod (2 * 2))) = 4 := by
    rw [orderOf_eq_iff (by decide)]
    refine ⟨by decide, fun m hm _ ↦ ?_⟩; interval_cases m <;> decide
  let toFin : AutCl (QuaternionGroup 2) → Fin 4 := fun x ↦
    if AutCl.natCard x ≤ 1 then 0 else if AutCl.natCard x ≤ 2 then 1
    else if AutCl.natCard x ≤ 4 then 2 else 3
  let invFin : Fin 4 → AutCl (QuaternionGroup 2)
    | 0 => AutCl.mk ⊥ | 1 => AutCl.mk (Subgroup.zpowers (QuaternionGroup.a (2 : ZMod (2 * 2))))
    | 2 => AutCl.mk (Subgroup.zpowers (QuaternionGroup.a (1 : ZMod (2 * 2)))) | 3 => AutCl.mk ⊤
  have hinv_card : ∀ i : Fin 4, AutCl.natCard (invFin i) =
      if i = 0 then 1 else if i = 1 then 2 else if i = 2 then 4 else 8 := by
    intro i; fin_cases i <;> dsimp [invFin]
    · rw [Subgroup.card_bot]
    · exact (QuaternionGroup.natCard_subgroup_eq_two_iff (by decide : (2 : ℕ) ≠ 0)).mpr rfl
    · rw [Nat.card_zpowers, ha1_ord]
    · rw [Subgroup.card_top, hcardQ8]
  have hdvd_eight : ∀ H : Subgroup (QuaternionGroup 2),
      Nat.card H = 1 ∨ Nat.card H = 2 ∨ Nat.card H = 4 ∨ Nat.card H = 8 := by
    intro H
    have hdvd : Nat.card H ∣ 8 := hcardQ8 ▸ Subgroup.card_subgroup_dvd_card H
    have hpos : 0 < Nat.card H := Nat.card_pos
    have hle : Nat.card H ≤ 8 := Nat.le_of_dvd (by decide) hdvd
    interval_cases h : Nat.card H <;> simp_all
  have htrans_four : ∀ H : Subgroup (QuaternionGroup 2), Nat.card H = 4 →
      AutRel (Subgroup.zpowers (QuaternionGroup.a (1 : ZMod (2 * 2)))) H := by
    intro H hH
    have hex : ∃ g ∈ H, orderOf g = 4 := by
      have : Fintype H := Fintype.ofFinite H
      have hcardH : Fintype.card H = 4 := by rw [← Nat.card_eq_fintype_card]; exact hH
      have hnot_exp2 : ¬ ∀ x : H, x ^ 2 = 1 := by
        intro hall
        have hsub : (H : Set (QuaternionGroup 2)) ⊆ {g | g ^ 2 = 1} := fun g hg ↦
          congrArg Subtype.val (hall ⟨g, hg⟩)
        have hle : Nat.card H ≤ Nat.card {g : QuaternionGroup 2 // g ^ 2 = 1} :=
          Nat.card_le_card_of_injective (Set.inclusion hsub) (Set.inclusion_injective hsub)
        rw [hH, QuaternionGroup.natCard_sq_eq_one (by decide : (2 : ℕ) ≠ 0)] at hle; omega
      push Not at hnot_exp2
      obtain ⟨⟨g, hgH⟩, hg2⟩ := hnot_exp2
      have hg2' : g ^ 2 ≠ 1 := fun h ↦ hg2 (Subtype.ext h)
      have hdvd4 : orderOf g ∣ 4 := by
        rw [← (Subgroup.orderOf_coe ⟨g, hgH⟩).symm, ← hcardH]; exact orderOf_dvd_card
      have hpos : 0 < orderOf g := orderOf_pos g
      have hne1 : orderOf g ≠ 1 := fun h ↦ hg2' (by rw [orderOf_eq_one_iff.mp h, one_pow])
      have hne2 : orderOf g ≠ 2 := fun h ↦ hg2' (by have hp := pow_orderOf_eq_one g; rwa [h] at hp)
      have hle4 : orderOf g ≤ 4 := Nat.le_of_dvd (by decide) hdvd4
      refine ⟨g, hgH, ?_⟩; interval_cases ho : orderOf g <;> simp_all
    obtain ⟨c, hcH, hcord⟩ := hex
    have hH_eq : Subgroup.zpowers c = H :=
      Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hcH)
        (by rw [Nat.card_zpowers, hcord, hH])
    have hcsq : c ^ 2 = QuaternionGroup.a (2 : ZMod (2 * 2)) :=
      (QuaternionGroup.orderOf_eq_two_iff (by decide : (2 : ℕ) ≠ 0)).mp
        (by rw [orderOf_pow, hcord]; decide)
    have hex_x : ∃ x : QuaternionGroup 2, x ∉ Subgroup.zpowers c := by
      by_contra hall; push Not at hall
      have h8 := congrArg (fun S : Subgroup (QuaternionGroup 2) ↦ Nat.card S)
        (eq_top_iff.mpr fun g _ ↦ hall g : Subgroup.zpowers c = ⊤)
      rw [Nat.card_zpowers, hcord, Subgroup.card_top, hcardQ8] at h8; omega
    obtain ⟨x, hx⟩ := hex_x
    have hnorm : (Subgroup.zpowers c).Normal := Subgroup.normal_of_index_eq_two <| by
      have hmul := Subgroup.card_mul_index (Subgroup.zpowers c)
      rw [Nat.card_zpowers, hcord, hcardQ8] at hmul; omega
    have hxsq : x ^ 2 = QuaternionGroup.a (2 : ZMod (2 * 2)) := by
      have hx_ne1 : x ≠ 1 := fun h ↦ hx (h ▸ one_mem _)
      have hx_ord_dvd : orderOf x ∣ 8 := by
        rw [← hcardQ8, Nat.card_eq_fintype_card]; exact orderOf_dvd_card
      have hx_ord_ne8 : orderOf x ≠ 8 := fun h8 ↦
        absurd (QuaternionGroup.isCyclic_iff.mp
          (isCyclic_iff_exists_orderOf_eq_natCard.mpr ⟨x, h8.trans hcardQ8.symm⟩)) (by decide)
      have hx_ord_ne2 : orderOf x ≠ 2 := fun h2 ↦ hx ((QuaternionGroup.orderOf_eq_two_iff
        (by decide : (2 : ℕ) ≠ 0)).mp h2 ▸ hcsq ▸ pow_mem (Subgroup.mem_zpowers c) 2)
      have hpos := orderOf_pos x; have hle8 : orderOf x ≤ 8 := Nat.le_of_dvd (by decide) hx_ord_dvd
      have h1 : orderOf x ≠ 1 := orderOf_eq_one_iff.not.mpr hx_ne1
      have hx_ord4 : orderOf x = 4 := by interval_cases ho : orderOf x <;> simp_all
      exact (QuaternionGroup.orderOf_eq_two_iff (by decide : (2 : ℕ) ≠ 0)).mp
        (by rw [orderOf_pow, hx_ord4]; decide)
    have hgen : Subgroup.closure ({c, x} : Set (QuaternionGroup 2)) = ⊤ := by
      have hsub : Subgroup.zpowers c < Subgroup.closure ({c, x} : Set (QuaternionGroup 2)) :=
        lt_of_le_of_ne (Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp))) fun heq ↦
          hx (heq ▸ Subgroup.subset_closure (by simp))
      have h4c : Nat.card (Subgroup.zpowers c) = 4 := by rw [Nat.card_zpowers, hcord]
      have h4lt : 4 < Nat.card (Subgroup.closure ({c, x} : Set (QuaternionGroup 2))) := by
        by_contra hle4; exact hsub.ne (Subgroup.eq_of_le_of_card_ge hsub.le (by omega))
      have hdvd : Nat.card (Subgroup.closure ({c, x} : Set (QuaternionGroup 2))) ∣ 8 :=
        hcardQ8 ▸ Subgroup.card_subgroup_dvd_card _
      have hle8 := Nat.le_of_dvd (by decide) hdvd
      have h8 : Nat.card (Subgroup.closure ({c, x} : Set (QuaternionGroup 2))) = 8 := by
        interval_cases hc : Nat.card (Subgroup.closure ({c, x} : Set (QuaternionGroup 2))) <;>
          simp_all
      exact Subgroup.eq_top_of_card_eq _ (h8.trans hcardQ8.symm)
    have hconj : x * c * x⁻¹ = c⁻¹ := by
      rcases Subgroup.mem_zpowers_iff.mp
        (hnorm.conj_mem c (Subgroup.mem_zpowers c) x) with ⟨k, hk⟩
      have hk_mod : x * c * x⁻¹ = c ^ (k % 4) := by rw [← hk, ← zpow_mod_orderOf, hcord]; rfl
      have hmod_cases : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
      rcases hmod_cases with h0 | h1 | h2 | h3
      · rw [h0, zpow_zero] at hk_mod
        have hc1 : c = 1 := by
          have := congrArg (fun g ↦ x⁻¹ * g * x) hk_mod; simpa [mul_assoc] using this
        rw [hc1, orderOf_one] at hcord; omega
      · rw [h1, zpow_one] at hk_mod
        have hcomm : Commute x c := mul_inv_eq_iff_eq_mul.mp hk_mod
        have hab : IsMulCommutative (QuaternionGroup 2) := by
          refine ⟨⟨fun a b ↦ ?_⟩⟩
          have ha : a ∈ Subgroup.closure ({c, x} : Set (QuaternionGroup 2)) := hgen ▸ trivial
          have hb : b ∈ Subgroup.closure ({c, x} : Set (QuaternionGroup 2)) := hgen ▸ trivial
          induction ha using Subgroup.closure_induction with
          | mem u hu =>
            induction hb using Subgroup.closure_induction with
            | mem v hv =>
              rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
              · rfl
              · exact hcomm.symm.eq
              · exact hcomm.eq
              · rfl
            | one => simp
            | mul v w _ _ ihv ihw => rw [← mul_assoc, ihv, mul_assoc, ihw, ← mul_assoc]
            | inv v _ ihv => calc u * v⁻¹ = v⁻¹ * (v * u) * v⁻¹ := by group
                _ = v⁻¹ * (u * v) * v⁻¹ := by rw [ihv]
                _ = v⁻¹ * u := by group
          | one => simp
          | mul u v _ _ ihu ihv => rw [mul_assoc, ihv, ← mul_assoc, ihu, mul_assoc]
          | inv u _ ihu => calc u⁻¹ * b = u⁻¹ * (b * u) * u⁻¹ := by group
              _ = u⁻¹ * (u * b) * u⁻¹ := by rw [ihu]
              _ = b * u⁻¹ := by group
        exact absurd (QuaternionGroup.commutative_iff.mp hab) (by decide)
      · rw [h2] at hk_mod
        have hord_l : orderOf (x * c * x⁻¹) = 4 := by
          rw [← MulAut.conj_apply, MulEquiv.orderOf_eq, hcord]
        have hord_r : orderOf (c ^ (2 : ℤ)) = 2 := by
          change orderOf (c ^ (2 : ℕ)) = 2; rw [orderOf_pow, hcord]; decide
        rw [hk_mod, hord_r] at hord_l; omega
      · rw [h3, show (3 : ℤ) = 4 - 1 by norm_num, zpow_sub,
          show (4 : ℤ) = (4 : ℕ) by norm_num, zpow_natCast, ← hcord, pow_orderOf_eq_one,
          zpow_one] at hk_mod
        simpa using hk_mod
    let f := QuaternionGroup.liftMulEquiv hcord (hxsq.trans hcsq.symm) hconj hx hgen
    refine ⟨f, ?_⟩
    dsimp [f]; rw [← hH_eq, MonoidHom.map_zpowers]; dsimp [MulEquiv.toMonoidHom]
    rw [QuaternionGroup.liftMulEquiv_apply, QuaternionGroup.liftHom_a_one]
  have hleft : Function.LeftInverse invFin toFin := by
    intro x; induction x using Quotient.inductionOn with
    | h H =>
      change invFin (toFin (AutCl.mk H)) = AutCl.mk H
      rcases hdvd_eight H with h1 | h2 | h4 | h8
      · have hto : toFin (AutCl.mk H) = 0 := by simp [toFin, h1]
        rw [hto]; dsimp [invFin]; rw [Subgroup.card_eq_one.mp h1]
      · have hto : toFin (AutCl.mk H) = 1 := by simp [toFin, h2]
        rw [hto]; dsimp [invFin]
        rw [(QuaternionGroup.natCard_subgroup_eq_two_iff (by decide : (2 : ℕ) ≠ 0)).mp h2]; rfl
      · have hto : toFin (AutCl.mk H) = 2 := by simp [toFin, h4]
        rw [hto]; dsimp [invFin]; exact AutCl.mk_eq_mk_iff.mpr (htrans_four H h4)
      · have hto : toFin (AutCl.mk H) = 3 := by simp [toFin, h8]
        rw [hto]; dsimp [invFin]; rw [Subgroup.eq_top_of_card_eq H (h8.trans hcardQ8.symm)]
  have hright : Function.RightInverse invFin toFin :=
    fun i ↦ by fin_cases i <;> simp [toFin, hinv_card]
  have hmono_inv : Monotone invFin := fun i j hij ↦ by
    have hsub : Subgroup.zpowers (QuaternionGroup.a (2 : ZMod (2 * 2))) ≤
        Subgroup.zpowers (QuaternionGroup.a (1 : ZMod (2 * 2))) := by
      rw [Subgroup.zpowers_le]; refine ⟨2, ?_⟩
      change QuaternionGroup.a (1 : ZMod (2 * 2)) ^ (2 : ℕ) =
        QuaternionGroup.a (2 : ZMod (2 * 2))
      rw [sq, QuaternionGroup.a_mul_a]; decide
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hij (by decide)
      | exact le_rfl
      | exact bot_le
      | exact le_top
      | exact AutCl.mk_le_mk_iff.mpr ⟨1, by
          change (Subgroup.zpowers _).map (MonoidHom.id _) ≤ _; rw [Subgroup.map_id]; exact hsub⟩
  refine { toEquiv := ⟨toFin, invFin, hleft, hright⟩, map_rel_iff' := ?_ }
  intro x y; constructor
  · intro hxy; have hle : invFin (toFin x) ≤ invFin (toFin y) := hmono_inv hxy
    rwa [hleft x, hleft y] at hle
  · intro hxy; have hcard := AutCl.natCard_le_of_le hxy; dsimp [toFin]; split_ifs <;> omega

end Examples

/-! ### 3. Section 2 Theorem 2.2 and Remark 3 -/

section ComplementedTransfer

private lemma le_of_lat_le {G : Type*} [Group G] [Finite G]
    (lat : Lattice (AutCl G)) (hlat : lat.toPartialOrder = AutCl.instPartialOrder)
    {a b : AutCl G} (hab : @LE.le (AutCl G) lat.toLE a b) : a ≤ b := by
  change @LE.le (AutCl G) lat.toPartialOrder.toLE a b at hab
  rw [hlat] at hab; exact hab

private lemma lat_le_of_le {G : Type*} [Group G] [Finite G]
    (lat : Lattice (AutCl G)) (hlat : lat.toPartialOrder = AutCl.instPartialOrder)
    {a b : AutCl G} (hab : a ≤ b) : @LE.le (AutCl G) lat.toLE a b := by
  rw [hlat]; exact hab

/-- **Theorem 2.2**: If $\mathrm{AutCl}(G)$ is a lattice (extending $\lesssim$) and
$[H], [K] \in \mathrm{AutCl}(G)$ are complements ($[H] \wedge' [K] = [\{e\}]$ and
$[H] \vee' [K] = [G]$), then $H \wedge K = \{e\}$ and $H \vee K = G$ in $L(G)$. -/
theorem AutCl.inf_eq_bot_and_sup_eq_top_of_lattice {G : Type*} [Group G] [Finite G]
    (lat : Lattice (AutCl G)) (hlat : lat.toPartialOrder = AutCl.instPartialOrder)
    {H K : Subgroup G}
    (hinf : @Min.min (AutCl G) lat.toMin (AutCl.mk H) (AutCl.mk K) = AutCl.mk ⊥)
    (hsup : @Max.max (AutCl G) lat.toMax (AutCl.mk H) (AutCl.mk K) = AutCl.mk ⊤) :
    H ⊓ K = ⊥ ∧ H ⊔ K = ⊤ := by
  constructor
  · have hle_lat : @LE.le (AutCl G) lat.toLE (AutCl.mk (H ⊓ K)) (AutCl.mk ⊥) := by
      rw [← hinf]
      exact @le_inf (AutCl G) lat.toSemilatticeInf _ _ _
        (lat_le_of_le lat hlat (AutCl.mk_le_mk_iff.mpr ⟨1, by
          change (H ⊓ K).map (MonoidHom.id G) ≤ H; rw [Subgroup.map_id]; exact inf_le_left⟩))
        (lat_le_of_le lat hlat (AutCl.mk_le_mk_iff.mpr ⟨1, by
          change (H ⊓ K).map (MonoidHom.id G) ≤ K; rw [Subgroup.map_id]; exact inf_le_right⟩))
    have hcard : Nat.card ↥(H ⊓ K) ≤ 1 := by
      simpa using AutCl.natCard_le_of_le (le_of_lat_le lat hlat hle_lat)
    exact (Subgroup.card_le_one_iff_eq_bot (H ⊓ K)).mp hcard
  · have hle_lat : @LE.le (AutCl G) lat.toLE (AutCl.mk ⊤) (AutCl.mk (H ⊔ K)) := by
      rw [← hsup]
      exact @sup_le (AutCl G) lat.toSemilatticeSup _ _ _
        (lat_le_of_le lat hlat (AutCl.mk_le_mk_iff.mpr ⟨1, by
          change H.map (MonoidHom.id G) ≤ H ⊔ K; rw [Subgroup.map_id]; exact le_sup_left⟩))
        (lat_le_of_le lat hlat (AutCl.mk_le_mk_iff.mpr ⟨1, by
          change K.map (MonoidHom.id G) ≤ H ⊔ K; rw [Subgroup.map_id]; exact le_sup_right⟩))
    have hcard : Nat.card G ≤ Nat.card ↥(H ⊔ K) := by
      simpa using AutCl.natCard_le_of_le (le_of_lat_le lat hlat hle_lat)
    exact Subgroup.eq_top_of_card_eq (H ⊔ K)
      (le_antisymm (Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card (H ⊔ K))) hcard)

private lemma bo_bot_eq {G : Type*} [Group G] [Finite G]
    (lat : Lattice (AutCl G)) (hlat : lat.toPartialOrder = AutCl.instPartialOrder)
    (bo : @BoundedOrder (AutCl G) lat.toLE) : @Bot.bot (AutCl G) bo.toBot = AutCl.mk ⊥ :=
  le_antisymm (le_of_lat_le lat hlat (@bot_le (AutCl G) lat.toLE bo.toOrderBot (AutCl.mk ⊥))) bot_le

private lemma bo_top_eq {G : Type*} [Group G] [Finite G]
    (lat : Lattice (AutCl G)) (hlat : lat.toPartialOrder = AutCl.instPartialOrder)
    (bo : @BoundedOrder (AutCl G) lat.toLE) : @Top.top (AutCl G) bo.toTop = AutCl.mk ⊤ :=
  le_antisymm le_top (le_of_lat_le lat hlat (@le_top (AutCl G) lat.toLE bo.toOrderTop (AutCl.mk ⊤)))

/-- If $\mathrm{AutCl}(G)$ is a complemented lattice (extending $\lesssim$), then $L(G)$ is also a
complemented lattice (Theorem 2.2). -/
theorem AutCl.complementedLattice_subgroup_of_complementedLattice {G : Type*} [Group G] [Finite G]
    (lat : Lattice (AutCl G)) (hlat : lat.toPartialOrder = AutCl.instPartialOrder)
    (bo : @BoundedOrder (AutCl G) lat.toLE)
    (hcomp : @ComplementedLattice (AutCl G) lat bo) :
    ComplementedLattice (Subgroup G) where
  exists_isCompl H := by
    obtain ⟨y, hy⟩ := @ComplementedLattice.exists_isCompl (AutCl G) lat bo hcomp (AutCl.mk H)
    induction y using Quotient.inductionOn with
    | h K =>
      have hinf := hy.inf_eq_bot.trans (bo_bot_eq lat hlat bo)
      have hsup := hy.sup_eq_top.trans (bo_top_eq lat hlat bo)
      obtain ⟨h1, h2⟩ := AutCl.inf_eq_bot_and_sup_eq_top_of_lattice lat hlat hinf hsup
      exact ⟨K, isCompl_iff.mpr ⟨disjoint_iff.mpr h1, codisjoint_iff.mpr h2⟩⟩

private theorem kleinFourComplemented :
    ComplementedLattice (Subgroup (Multiplicative (ZMod 2 × ZMod 2))) where
  exists_isCompl H := by
    have hcardK4 : Nat.card (Multiplicative (ZMod 2 × ZMod 2)) = 4 := by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod]
    have hdvd4 : ∀ d : ℕ, d ∣ 4 → d = 1 ∨ d = 2 ∨ d = 4 := fun d hd ↦ by
      have := Nat.le_of_dvd (by decide) hd; interval_cases d <;> simp_all
    rcases hdvd4 (Nat.card ↥H) (hcardK4 ▸ Subgroup.card_subgroup_dvd_card H) with h1 | h2 | h4
    · rw [Subgroup.card_eq_one.mp h1]; exact ⟨⊤, isCompl_bot_top⟩
    · have hex_not : ∃ y : Multiplicative (ZMod 2 × ZMod 2), y ∉ H := by
        by_contra hall; push Not at hall
        have htop : H = ⊤ := eq_top_iff.mpr fun g _ ↦ hall g
        rw [htop, Subgroup.card_top, hcardK4] at h2; omega
      obtain ⟨y, hyH⟩ := hex_not
      have hy_ne1 : y ≠ 1 := fun h1 ↦ hyH (h1 ▸ one_mem _)
      have hy_sq : y ^ 2 = 1 := by
        obtain ⟨⟨a, b⟩, rfl⟩ := Multiplicative.ofAdd.surjective y
        fin_cases a <;> fin_cases b <;> decide
      have hy_ord : orderOf y = 2 := by
        rw [orderOf_eq_iff (by decide)]
        refine ⟨hy_sq, fun m hm _ ↦ ?_⟩; interval_cases m; exact fun h1 ↦ hy_ne1 (by simpa using h1)
      set K : Subgroup (Multiplicative (ZMod 2 × ZMod 2)) := Subgroup.zpowers y
      have hcardK : Nat.card ↥K = 2 := by rw [Nat.card_zpowers, hy_ord]
      have hinf : H ⊓ K = ⊥ := by
        have hle2 : Nat.card ↥(H ⊓ K) ≤ 2 := (Subgroup.card_le_of_le inf_le_right).trans_eq hcardK
        have hne2 : Nat.card ↥(H ⊓ K) ≠ 2 := fun heq ↦ by
          have hKeq : H ⊓ K = K := Subgroup.eq_of_le_of_card_ge inf_le_right (by omega)
          have hyK : y ∈ H ⊓ K := hKeq.symm ▸ Subgroup.mem_zpowers y
          exact hyH hyK.1
        have hpos' : 0 < Nat.card ↥(H ⊓ K) := Nat.card_pos
        exact Subgroup.card_eq_one.mp (by omega)
      have hsup : H ⊔ K = ⊤ := by
        have hlt : 2 < Nat.card ↥(H ⊔ K) := by
          by_contra hle2
          have hHeq : H = H ⊔ K := Subgroup.eq_of_le_of_card_ge le_sup_left (by omega)
          exact hyH (hHeq ▸ (le_sup_right : K ≤ H ⊔ K) (Subgroup.mem_zpowers y))
        have h4'' : Nat.card ↥(H ⊔ K) = 4 := by
          rcases hdvd4 (Nat.card ↥(H ⊔ K)) (hcardK4 ▸ Subgroup.card_subgroup_dvd_card (H ⊔ K)) with
            c1 | c2 | c4 <;> omega
        exact Subgroup.eq_top_of_card_eq (H ⊔ K) (h4''.trans hcardK4.symm)
      exact ⟨K, isCompl_iff.mpr ⟨disjoint_iff.mpr hinf, codisjoint_iff.mpr hsup⟩⟩
    · rw [Subgroup.eq_top_of_card_eq H (h4.trans hcardK4.symm)]; exact ⟨⊥, isCompl_top_bot⟩

/-- **Remark 3**: $L(\mathbb{Z}_2 \times \mathbb{Z}_2)$ is complemented while
$\mathrm{AutCl}(\mathbb{Z}_2 \times \mathbb{Z}_2)$ is not complemented under any lattice structure
extending $\lesssim$. -/
theorem AutCl.not_complementedLattice_kleinFour :
    ∃ (G : Type) (_ : Group G) (_ : Finite G),
      ComplementedLattice (Subgroup G) ∧
      ∀ (lat : Lattice (AutCl G)) (_ : lat.toPartialOrder = AutCl.instPartialOrder)
        (bo : @BoundedOrder (AutCl G) lat.toLE),
        ¬ @ComplementedLattice (AutCl G) lat bo := by
  let e := AutCl.kleinFourOrderIsoFinThree
  refine ⟨Multiplicative (ZMod 2 × ZMod 2), inferInstance, inferInstance,
    kleinFourComplemented, fun lat hlat bo hcomp ↦ ?_⟩
  obtain ⟨y, hy⟩ := @ComplementedLattice.exists_isCompl
    (AutCl (Multiplicative (ZMod 2 × ZMod 2))) lat bo hcomp (e.symm 1)
  have h1 := hy.inf_eq_bot.trans (bo_bot_eq lat hlat bo)
  have h2 := hy.sup_eq_top.trans (bo_top_eq lat hlat bo)
  have hbot : e (AutCl.mk ⊥) = 0 :=
    le_antisymm ((e.monotone (bot_le : AutCl.mk ⊥ ≤ e.symm 0)).trans_eq (e.apply_symm_apply 0))
      (Fin.zero_le _)
  have htop : e (AutCl.mk ⊤) = 2 :=
    le_antisymm (Fin.le_last _)
      ((e.apply_symm_apply 2).symm.trans_le (e.monotone (le_top : e.symm 2 ≤ AutCl.mk ⊤)))
  have hmin : min 1 (e y) = 0 := by
    have : e (@Min.min _ lat.toMin (e.symm 1) y) = min 1 (e y) := by
      apply le_antisymm
      · exact le_min
          ((e.monotone (le_of_lat_le lat hlat
            (@inf_le_left _ lat.toSemilatticeInf (e.symm 1) y))).trans_eq (e.apply_symm_apply 1))
          (e.monotone (le_of_lat_le lat hlat (@inf_le_right _ lat.toSemilatticeInf (e.symm 1) y)))
      · have hle' := @le_inf _ lat.toSemilatticeInf (e.symm (min 1 (e y))) (e.symm 1) y
          (lat_le_of_le lat hlat (e.symm.monotone (min_le_left 1 (e y))))
          (lat_le_of_le lat hlat ((e.symm.monotone (min_le_right 1 (e y))).trans_eq
            (e.symm_apply_apply y)))
        exact (e.apply_symm_apply (min 1 (e y))).symm.trans_le
          (e.monotone (le_of_lat_le lat hlat hle'))
    rw [← this, h1, hbot]
  have hmax : max 1 (e y) = 2 := by
    have : e (@Max.max _ lat.toMax (e.symm 1) y) = max 1 (e y) := by
      apply le_antisymm
      · have hle' := @sup_le _ lat.toSemilatticeSup (e.symm 1) y (e.symm (max 1 (e y)))
          (lat_le_of_le lat hlat (e.symm.monotone (le_max_left 1 (e y))))
          (lat_le_of_le lat hlat ((e.symm_apply_apply y).symm.trans_le
            (e.symm.monotone (le_max_right 1 (e y)))))
        exact (e.monotone (le_of_lat_le lat hlat hle')).trans_eq (e.apply_symm_apply (max 1 (e y)))
      · exact max_le
          ((e.apply_symm_apply 1).symm.trans_le
            (e.monotone (le_of_lat_le lat hlat (@le_sup_left _ lat.toSemilatticeSup (e.symm 1) y))))
          (e.monotone (le_of_lat_le lat hlat (@le_sup_right _ lat.toSemilatticeSup (e.symm 1) y)))
    rw [← this, h2, htop]
  generalize hey : e y = v
  fin_cases v <;> simp_all

end ComplementedTransfer

/-! ### 4. Section 2 Theorem 2.6 (Birkhoff's $M_3$–$N_5$ Theorem) -/

section BirkhoffTheorem

/-- **Theorem 2.6 (Birkhoff's $M_3$–$N_5$ theorem)**: A lattice $L$ is distributive if and only if
it contains neither a sublattice isomorphic to the pentagon $N_5$ nor a sublattice isomorphic to
the diamond $M_3$. -/
theorem isDistribLattice_iff_not_exists_sublattice {L : Type*} [Lattice L] :
    (∀ a b c : L, (a ⊔ b) ⊓ (a ⊔ c) ≤ a ⊔ (b ⊓ c)) ↔
      (¬ ∃ S : Sublattice L, Nonempty (S ≃o PentagonN5)) ∧
        (¬ ∃ S : Sublattice L, Nonempty (S ≃o ModularM (Fin 3))) :=
  Order.birkhoff_distrib_iff_not_exists_sublattice L

/-- Construct a `DistribLattice L` instance on any lattice $L$ containing neither $N_5$ nor $M_3$
as a sublattice. -/
@[instance_reducible]
def distribLatticeOfNoPentagonDiamond {L : Type*} [Lattice L]
    (hnoN5 : ¬ ∃ S : Sublattice L, Nonempty (S ≃o PentagonN5))
    (hnoM3 : ¬ ∃ S : Sublattice L, Nonempty (S ≃o ModularM (Fin 3))) :
    DistribLattice L where
  le_sup_inf := isDistribLattice_iff_not_exists_sublattice.mpr ⟨hnoN5, hnoM3⟩

private lemma le_sup_inf_of_orderIso_distrib {α β : Type*} [PartialOrder α] [DistribLattice β]
    (e : α ≃o β) :
    let _ : Lattice α := latticeOfOrderIso e
    ∀ x y z : α, (x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ (y ⊓ z) := by
  intro _ x y z
  rw [← e.map_rel_iff]
  have h1 : e ((x ⊔ y) ⊓ (x ⊔ z)) = e (x ⊔ y) ⊓ e (x ⊔ z) := e.apply_symm_apply _
  have h2 : e (x ⊔ y) = e x ⊔ e y := e.apply_symm_apply _
  have h3 : e (x ⊔ z) = e x ⊔ e z := e.apply_symm_apply _
  have h4 : e (x ⊔ (y ⊓ z)) = e x ⊔ e (y ⊓ z) := e.apply_symm_apply _
  have h5 : e (y ⊓ z) = e y ⊓ e z := e.apply_symm_apply _
  rw [h1, h2, h3, h4, h5]
  exact le_sup_inf

/-- Any poset order-isomorphic to a distributive lattice has no sublattice isomorphic to $N_5$
under the induced lattice structure `latticeOfOrderIso e`. -/
theorem not_exists_sublattice_pentagon_of_orderIso {α β : Type*}
    [PartialOrder α] [DistribLattice β] (e : α ≃o β) :
    let _ : Lattice α := latticeOfOrderIso e
    ¬ ∃ S : Sublattice α, Nonempty (S ≃o PentagonN5) := by
  let _ : Lattice α := latticeOfOrderIso e
  exact (isDistribLattice_iff_not_exists_sublattice.mp (le_sup_inf_of_orderIso_distrib e)).1

/-- Any poset order-isomorphic to a distributive lattice has no sublattice isomorphic to $M_3$
under the induced lattice structure `latticeOfOrderIso e`. -/
theorem not_exists_sublattice_diamond_of_orderIso {α β : Type*}
    [PartialOrder α] [DistribLattice β] (e : α ≃o β) :
    let _ : Lattice α := latticeOfOrderIso e
    ¬ ∃ S : Sublattice α, Nonempty (S ≃o ModularM (Fin 3)) := by
  let _ : Lattice α := latticeOfOrderIso e
  exact (isDistribLattice_iff_not_exists_sublattice.mp (le_sup_inf_of_orderIso_distrib e)).2

end BirkhoffTheorem

/-! ### 5. Unconditional Non-Degenerate Witnesses -/

/-- Unconditional non-degenerate witness showing that distinct cyclic subgroups of order $2$ in
$\mathbb{Z}_2 \times \mathbb{Z}_2$ lie in the same automorphic class, and that the distributive
lattice `Bool × Bool` contains no $N_5$ sublattice. -/
theorem witness_kleinFour_autCl_and_birkhoff :
    AutCl.mk (Subgroup.zpowers (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2))) =
      AutCl.mk (Subgroup.zpowers (Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 2))) ∧
    ¬ ∃ S : Sublattice (Bool × Bool), Nonempty (S ≃o PentagonN5) := by
  refine ⟨AutCl.mk_eq_mk_iff.mpr ?_,
    (isDistribLattice_iff_not_exists_sublattice.mp (fun _ _ _ ↦ le_sup_inf)).1⟩
  refine ⟨
    { toFun := fun x ↦ Multiplicative.ofAdd ((Multiplicative.toAdd x).2, (Multiplicative.toAdd x).1)
      invFun := fun x ↦ Multiplicative.ofAdd ((Multiplicative.toAdd x).2,
        (Multiplicative.toAdd x).1)
      left_inv := fun x ↦ by obtain ⟨⟨a, b⟩, rfl⟩ := Multiplicative.ofAdd.surjective x; rfl
      right_inv := fun x ↦ by obtain ⟨⟨a, b⟩, rfl⟩ := Multiplicative.ofAdd.surjective x; rfl
      map_mul' := fun x y ↦ by
        obtain ⟨⟨a₁, b₁⟩, rfl⟩ := Multiplicative.ofAdd.surjective x
        obtain ⟨⟨a₂, b₂⟩, rfl⟩ := Multiplicative.ofAdd.surjective y; rfl }, ?_⟩
  rw [MonoidHom.map_zpowers]; rfl

end Papers.arxiv_2511_00433

end
