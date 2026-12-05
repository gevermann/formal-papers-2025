module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiqi Zhou, "Spectrality of Prime Size
   Tiles", arXiv:2509.23752v7, https://arxiv.org/abs/2509.23752v7. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_23752.Preliminaries

import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Periodicity Reduction for Prime-Size Tiles in `ℤ^d`

Proof of Lemma 2 (`LmPeriodicity`) of `arXiv:2509.23752v7`: if $p$ is a prime number and
$A \subset \mathbb{Z}^d$ with $|A| = p$ tiles $\mathbb{Z}^d$, then there exist $n \ge 1$ and
$B' \subseteq \mathbb{Z}_n^d$ such that $\pi_n|_A$ is injective and
$\pi_n(A) \oplus B' = \mathbb{Z}_n^d$.

Formalization notes: None.

The proof proceeds directly under standard Lean axioms:
1. Translate $A$ so that $0 \in A_0$ and $A_0 \oplus B_0 = \mathbb{Z}^d$.
2. Partition $p$-tuples $\alpha : \mathbb{Z}/p\mathbb{Z} \to A_0$ into constant tuples and free
   $\mathbb{Z}/p\mathbb{Z}$-orbits of size $p$ to deduce
   $\sum_{a \in A_0} \mathbf{1}_{B_0}(z - p a) \equiv |A_0|^{p-1} \equiv 0 \pmod p$.
3. Since $0 \le \sum_{a \in A_0} \mathbf{1}_{B_0}(z - p a) \le p$, the sum is either $0$ or $p$,
   forcing $B_0$ to be $p a$-periodic for every $a \in A_0$ and hence $p L$-periodic for
   $L = \langle A_0 \rangle \le \mathbb{Z}^d$.
4. Extend $L \otimes \mathbb{Q}$ to a direct sum decomposition in $\mathbb{Q}^d$ to obtain a
   complementary subgroup $K \le \mathbb{Z}^d$ with $L \cap K = \{0\}$ and
   $M \mathbb{Z}^d \le L + K$ for some $M \ge 1$, producing a $p M \mathbb{Z}^d$-periodic tiling
   complement of $A$, and projecting modulo a suitable multiple $n$ of $p M$.
-/

@[expose] public section

open scoped BigOperators Pointwise

namespace Papers.arxiv_2509_23752

section PeriodicityHelpers

private lemma sum_indicator_sub_eq_one {d : ℕ} (A₀ : Finset (Fin d → ℤ))
    {B₀ : Set (Fin d → ℤ)} (htile : IsLatticeTilingPair A₀ B₀) (x : Fin d → ℤ) :
    (∑ a ∈ A₀, B₀.indicator (fun _ ↦ (1 : ℤ)) (x - a)) = 1 := by
  obtain ⟨⟨⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩⟩, hab₀, huniq⟩ :=
    AddSubgroup.isComplement_iff_existsUnique.mp htile x
  have hb₀_eq : b₀ = x - a₀ := eq_sub_of_add_eq' hab₀
  rw [Finset.sum_eq_single a₀]
  · exact Set.indicator_of_mem (hb₀_eq ▸ hb₀) _
  · intro a ha hne
    refine Set.indicator_of_notMem (fun hmem ↦ ?_) _
    have h1 : (⟨⟨a, ha⟩, ⟨x - a, hmem⟩⟩ : A₀ × B₀) = ⟨⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩⟩ :=
      huniq ⟨⟨a, ha⟩, ⟨x - a, hmem⟩⟩ (add_sub_cancel a x)
    exact hne (congrArg (fun q : A₀ × B₀ ↦ q.1.1) h1)
  · intro hnot
    exact absurd ha₀ hnot

private lemma sum_p_fold_mod_eq {d p : ℕ} [NeZero p] (hp : Nat.Prime p)
    (A₀ : Finset (Fin d → ℤ)) (hcard : A₀.card = p)
    {B₀ : Set (Fin d → ℤ)} (htile : IsLatticeTilingPair A₀ B₀) (z : Fin d → ℤ) :
    (p : ℤ) ∣ ∑ α : ZMod p → A₀,
      B₀.indicator (fun _ ↦ (1 : ℤ)) (z - ∑ i : ZMod p, (α i : Fin d → ℤ)) := by
  let eFin : ZMod p ≃ Fin p := (ZMod.finEquiv p).toEquiv.symm
  have hpk : ∃ k : ℕ, p = k + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.pos).symm⟩
  rcases hpk with ⟨k, rfl⟩
  let eTuple : (ZMod (k + 1) → A₀) ≃ A₀ × (Fin k → A₀) :=
    (Equiv.piCongrLeft (fun _ ↦ A₀) eFin).trans (Fin.consEquiv (fun _ ↦ A₀)).symm
  have hsum_split :
      (∑ α : ZMod (k + 1) → A₀,
          B₀.indicator (fun _ ↦ (1 : ℤ)) (z - ∑ i : ZMod (k + 1), (α i : Fin d → ℤ))) =
        ∑ β : Fin k → A₀, ∑ a : A₀,
          B₀.indicator (fun _ ↦ (1 : ℤ)) ((z - ∑ j : Fin k, (β j : Fin d → ℤ)) - a.1) := by
    rw [Fintype.sum_equiv eTuple _ (fun q : A₀ × (Fin k → A₀) ↦
        B₀.indicator (fun _ ↦ (1 : ℤ)) ((z - ∑ j : Fin k, (q.2 j : Fin d → ℤ)) - q.1.1)) ?_]
    · exact Fintype.sum_prod_type_right _
    · intro α
      congr 1
      have hsum_i :
          (∑ i : ZMod (k + 1), (α i : Fin d → ℤ)) =
            (eTuple α).1.1 + ∑ j : Fin k, ((eTuple α).2 j : Fin d → ℤ) := by
        have heq :
            (∑ i : ZMod (k + 1), (α i : Fin d → ℤ)) =
              ∑ i : Fin (k + 1), (α (eFin.symm i) : Fin d → ℤ) :=
          (Fintype.sum_equiv eFin
            (fun i : ZMod (k + 1) ↦ (α i : Fin d → ℤ))
            (fun i : Fin (k + 1) ↦ (α (eFin.symm i) : Fin d → ℤ))
            fun i ↦ by simp).symm
        rw [heq, Fin.sum_univ_succ]
        rfl
      rw [hsum_i, sub_add_eq_sub_sub_swap]
  rw [hsum_split]
  have hinner : ∀ β : Fin k → A₀,
      (∑ a : A₀,
          B₀.indicator (fun _ ↦ (1 : ℤ)) ((z - ∑ j : Fin k, (β j : Fin d → ℤ)) - a.1)) = 1 := by
    intro β
    rw [Finset.sum_coe_sort A₀ (fun a ↦
      B₀.indicator (fun _ ↦ (1 : ℤ)) ((z - ∑ j : Fin k, (β j : Fin d → ℤ)) - a))]
    exact sum_indicator_sub_eq_one A₀ htile _
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
    Fintype.card_fin, nsmul_eq_mul, mul_one, hcard]
  have hk_pos : 1 ≤ k := by
    have h2 : 2 ≤ k + 1 := hp.two_le
    omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk_pos
  rw [pow_succ']
  exact_mod_cast dvd_mul_right (m + 1 + 1) ((m + 1 + 1) ^ m)

private lemma sum_diag_mod_eq {d p : ℕ} [NeZero p] (hp : Nat.Prime p)
    (A₀ : Finset (Fin d → ℤ)) (B₀ : Set (Fin d → ℤ)) (z : Fin d → ℤ) :
    (p : ℤ) ∣
      (∑ α : ZMod p → A₀,
          B₀.indicator (fun _ ↦ (1 : ℤ)) (z - ∑ i : ZMod p, (α i : Fin d → ℤ))) -
        ∑ a ∈ A₀, B₀.indicator (fun _ ↦ (1 : ℤ)) (z - (p : ℤ) • a) := by
  classical
  let g : (ZMod p → A₀) → ℤ := fun α ↦
    B₀.indicator (fun _ ↦ (1 : ℤ)) (z - ∑ i : ZMod p, (α i : Fin d → ℤ))
  let Diag : Finset (ZMod p → A₀) := Finset.univ.filter fun α ↦ ∀ i : ZMod p, α i = α 0
  let OffDiag : Finset (ZMod p → A₀) := Finset.univ.filter fun α ↦ ¬ ∀ i : ZMod p, α i = α 0
  have hsplit : ∑ α : ZMod p → A₀, g α = (∑ α ∈ Diag, g α) + ∑ α ∈ OffDiag, g α := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun α ↦ ∀ i : ZMod p, α i = α 0)]
  have hdiag : ∑ α ∈ Diag, g α =
      ∑ a ∈ A₀, B₀.indicator (fun _ ↦ (1 : ℤ)) (z - (p : ℤ) • a) := by
    rw [← Finset.sum_coe_sort A₀
      (fun a ↦ B₀.indicator (fun _ ↦ (1 : ℤ)) (z - (p : ℤ) • a))]
    refine Finset.sum_bij (fun α _ ↦ α 0) (fun α _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro α₁ h₁ α₂ h₂ heq
      ext i
      rw [(Finset.mem_filter.mp h₁).2 i, (Finset.mem_filter.mp h₂).2 i, heq]
    · intro a _
      refine ⟨fun _ ↦ a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ ↦ rfl⟩, rfl⟩
    · intro α hα
      dsimp only [g]
      congr 2
      have hconst : ∑ i : ZMod p, (α i : Fin d → ℤ) = (p : ℤ) • (α 0 : Fin d → ℤ) := by
        have h1 : ∑ i : ZMod p, (α i : Fin d → ℤ) = ∑ _i : ZMod p, (α 0 : Fin d → ℤ) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [(Finset.mem_filter.mp hα).2 i]
        rw [h1, Finset.sum_const, Finset.card_univ, ZMod.card, natCast_zsmul]
      rw [hconst]
  rw [hsplit, hdiag, add_sub_cancel_left]
  let vadd : ZMod p → (ZMod p → A₀) → (ZMod p → A₀) := fun r α i ↦ α (i + r)
  have hzero_vadd : ∀ α : ZMod p → A₀, vadd 0 α = α := fun α ↦ by
    ext i
    simp [vadd]
  have hadd_vadd : ∀ (r₁ r₂ : ZMod p) (α : ZMod p → A₀),
      vadd (r₁ + r₂) α = vadd r₁ (vadd r₂ α) := fun r₁ r₂ α ↦ by
    ext i
    simp [vadd, add_assoc]
  have hg_inv : ∀ (r : ZMod p) (α : ZMod p → A₀), g (vadd r α) = g α := by
    intro r α
    simp only [g, vadd]
    congr 2
    exact Fintype.sum_equiv (Equiv.addRight r) _ _ fun i ↦ rfl
  have hoff_inv : ∀ (r : ZMod p) (α : ZMod p → A₀),
      vadd r α ∈ OffDiag ↔ α ∈ OffDiag := by
    intro r α
    simp only [OffDiag, vadd, Finset.mem_filter, Finset.mem_univ, true_and, not_iff_not]
    constructor
    · intro h i
      have hi : α (i - r + r) = α (0 + r) := h (i - r)
      have h0 : α (-r + r) = α (0 + r) := h (-r)
      rw [sub_add_cancel] at hi
      rw [neg_add_cancel] at h0
      exact hi.trans h0.symm
    · intro h i
      exact (h (i + r)).trans (h (0 + r)).symm
  let sOrb : Setoid (ZMod p → A₀) :=
    { r := fun α β ↦ ∃ r : ZMod p, vadd r α = β
      iseqv :=
        { refl := fun α ↦ ⟨0, hzero_vadd α⟩
          symm := fun ⟨r, hr⟩ ↦ ⟨-r, by rw [← hr, ← hadd_vadd, neg_add_cancel, hzero_vadd]⟩
          trans := fun ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ ↦ ⟨r₂ + r₁, by rw [hadd_vadd, hr₁, hr₂]⟩ } }
  let Q := Quotient sOrb
  have hfiber : ∑ α ∈ OffDiag, g α =
      ∑ q : Q, ∑ α ∈ OffDiag.filter (fun α ↦ Quotient.mk sOrb α = q), g α := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun α ↦ Quotient.mk sOrb α)
      (fun _ _ ↦ Finset.mem_univ _)]
  rw [hfiber]
  refine Finset.dvd_sum fun q _ ↦ ?_
  set F := OffDiag.filter (fun α ↦ Quotient.mk sOrb α = q)
  by_cases hF : F = ∅
  · simp [hF]
  · obtain ⟨α₀, hα₀⟩ := Finset.nonempty_iff_ne_empty.mpr hF
    obtain ⟨hα₀_off, hq_eq⟩ := Finset.mem_filter.mp hα₀
    have hconst_F : ∀ α ∈ F, g α = g α₀ := by
      intro α hα
      have hmk : Quotient.mk sOrb α = Quotient.mk sOrb α₀ :=
        (Finset.mem_filter.mp hα).2.trans hq_eq.symm
      obtain ⟨r, hr⟩ := Quotient.exact hmk
      change vadd r α = α₀ at hr
      rw [← hr]
      exact (hg_inv r α).symm
    rw [Finset.sum_congr rfl hconst_F, Finset.sum_const, nsmul_eq_mul]
    have hcard_F : F.card = p := by
      let ψ : ZMod p → F := fun r ↦ ⟨vadd r α₀, Finset.mem_filter.mpr
        ⟨(hoff_inv r α₀).mpr hα₀_off,
          hq_eq ▸ Quotient.sound (⟨-r, by rw [← hadd_vadd, neg_add_cancel, hzero_vadd]⟩ :
            sOrb.r (vadd r α₀) α₀)⟩⟩
      have hbij : Function.Bijective ψ := by
        constructor
        · intro r₁ r₂ h
          have hv : vadd r₁ α₀ = vadd r₂ α₀ := congrArg Subtype.val h
          have hsub : vadd (r₁ - r₂) α₀ = α₀ := by
            rw [sub_eq_add_neg, add_comm, hadd_vadd, hv, ← hadd_vadd, neg_add_cancel, hzero_vadd]
          let S : AddSubgroup (ZMod p) :=
            { carrier := {r : ZMod p | vadd r α₀ = α₀}
              zero_mem' := hzero_vadd α₀
              add_mem' := fun {a b} (ha : vadd a α₀ = α₀) (hb : vadd b α₀ = α₀) ↦ by
                change vadd (a + b) α₀ = α₀
                rw [hadd_vadd, hb, ha]
              neg_mem' := fun {a} (ha : vadd a α₀ = α₀) ↦ by
                change vadd (-a) α₀ = α₀
                calc vadd (-a) α₀ = vadd (-a) (vadd a α₀) := by rw [ha]
                  _ = vadd (-a + a) α₀ := (hadd_vadd (-a) a α₀).symm
                  _ = α₀ := by rw [neg_add_cancel, hzero_vadd] }
          have hdvd : Nat.card S.toSubgroup ∣ Nat.card (Multiplicative (ZMod p)) :=
            Subgroup.card_subgroup_dvd_card S.toSubgroup
          have hcardS_eq : Nat.card S = Nat.card S.toSubgroup := rfl
          rw [← hcardS_eq] at hdvd
          simp_rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card] at hdvd
          rcases (Nat.dvd_prime hp).mp hdvd with h1 | hp_card
          · have hsub_mem : r₁ - r₂ ∈ S := hsub
            have h0_mem : (0 : ZMod p) ∈ S := S.zero_mem
            have h1' : Nat.card S = 1 := (Nat.card_eq_fintype_card).trans h1
            have hsubsingleton : Subsingleton S :=
              (Nat.card_eq_one_iff_unique.mp h1').1
            have heq0 : (⟨r₁ - r₂, hsub_mem⟩ : S) = ⟨0, h0_mem⟩ :=
              Subsingleton.elim _ _
            exact sub_eq_zero.mp (congrArg Subtype.val heq0)
          · exfalso
            have htop : S.toSubgroup = ⊤ :=
              Subgroup.eq_top_of_card_eq S.toSubgroup
                (by
                  rw [← hcardS_eq, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
                    Fintype.card_multiplicative, ZMod.card]
                  exact hp_card)
            have hall : ∀ i : ZMod p, α₀ i = α₀ 0 := by
              intro i
              have hi_top : Multiplicative.ofAdd i ∈ S.toSubgroup :=
                htop ▸ Subgroup.mem_top _
              have hi : i ∈ S := hi_top
              have hi' : vadd i α₀ = α₀ := hi
              have h0i := congrFun hi' 0
              dsimp only [vadd] at h0i
              rw [zero_add] at h0i
              exact h0i
            exact (Finset.mem_filter.mp hα₀_off).2 hall
        · rintro ⟨α, hα⟩
          have hmk : Quotient.mk sOrb α = Quotient.mk sOrb α₀ :=
            (Finset.mem_filter.mp hα).2.trans hq_eq.symm
          obtain ⟨r, hr⟩ := sOrb.symm (Quotient.exact hmk)
          exact ⟨r, Subtype.ext hr⟩
      have hcard := Fintype.card_of_bijective hbij
      rw [ZMod.card, Fintype.card_coe] at hcard
      exact hcard.symm
    rw [hcard_F]
    exact dvd_mul_right _ _

private lemma periodic_along_generators {d p : ℕ} (hp : Nat.Prime p)
    (A₀ : Finset (Fin d → ℤ)) (hcard : A₀.card = p) (h0 : (0 : Fin d → ℤ) ∈ A₀)
    {B₀ : Set (Fin d → ℤ)} (htile : IsLatticeTilingPair A₀ B₀)
    (x : Fin d → ℤ) {a : Fin d → ℤ} (ha : a ∈ A₀) :
    x + (p : ℤ) • a ∈ B₀ ↔ x ∈ B₀ := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let z : Fin d → ℤ := x + (p : ℤ) • a
  have hdvd1 := sum_p_fold_mod_eq hp A₀ hcard htile z
  have hdvd2 := sum_diag_mod_eq hp A₀ B₀ z
  have hdvd : (p : ℤ) ∣ ∑ u ∈ A₀, B₀.indicator (fun _ ↦ (1 : ℤ)) (z - (p : ℤ) • u) :=
    (dvd_sub_right hdvd1).mp hdvd2
  set S : ℤ := ∑ u ∈ A₀, B₀.indicator (fun _ ↦ (1 : ℤ)) (z - (p : ℤ) • u)
  have h0_le : 0 ≤ S :=
    Finset.sum_nonneg fun u _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hle_p : S ≤ p := by
    have hle1 : S ≤ ∑ _u ∈ A₀, (1 : ℤ) :=
      Finset.sum_le_sum fun u _ ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) _
    simpa [hcard] using hle1
  rcases hdvd with ⟨k, hk⟩
  have hk_cases : k = 0 ∨ k = 1 := by
    have hp_pos : (0 : ℤ) < p := Nat.cast_pos.mpr hp.pos
    have hk0 : 0 ≤ k := nonneg_of_mul_nonneg_right (hk ▸ h0_le) hp_pos
    have hk1 : k < 2 := by
      by_contra h2
      push Not at h2
      have hmul : (p : ℤ) * 2 ≤ (p : ℤ) * k :=
        mul_le_mul_of_nonneg_left h2 hp_pos.le
      omega
    omega
  have heq : B₀.indicator (fun _ ↦ (1 : ℤ)) (z - (p : ℤ) • a) =
      B₀.indicator (fun _ ↦ (1 : ℤ)) (z - (p : ℤ) • (0 : Fin d → ℤ)) := by
    rcases hk_cases with rfl | rfl
    · rw [mul_zero] at hk
      have hall0 : ∀ u ∈ A₀, B₀.indicator (fun _ ↦ (1 : ℤ)) (z - (p : ℤ) • u) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg
          (fun u _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)).mp hk
      rw [hall0 a ha, hall0 0 h0]
    · rw [mul_one] at hk
      have hk' : S = ∑ _u ∈ A₀, (1 : ℤ) := by simpa [hcard] using hk
      have hall1 : ∀ u ∈ A₀, B₀.indicator (fun _ ↦ (1 : ℤ)) (z - (p : ℤ) • u) = 1 :=
        (Finset.sum_eq_sum_iff_of_le
          (fun u _ ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) (z - (p : ℤ) • u))).mp hk'
      rw [hall1 a ha, hall1 0 h0]
  have hz_a : z - (p : ℤ) • a = x := by simp [z]
  have hz_0 : z - (p : ℤ) • (0 : Fin d → ℤ) = x + (p : ℤ) • a := by simp [z]
  rw [hz_a, hz_0] at heq
  by_cases hxB : x ∈ B₀ <;> by_cases hxpB : x + (p : ℤ) • a ∈ B₀
  · exact iff_of_true hxpB hxB
  · rw [Set.indicator_of_mem hxB, Set.indicator_of_notMem hxpB] at heq
    exact absurd heq one_ne_zero
  · rw [Set.indicator_of_notMem hxB, Set.indicator_of_mem hxpB] at heq
    exact absurd heq zero_ne_one
  · exact iff_of_false hxpB hxB

private lemma periodic_along_closure {d p : ℕ} (hp : Nat.Prime p)
    (A₀ : Finset (Fin d → ℤ)) (hcard : A₀.card = p) (h0 : (0 : Fin d → ℤ) ∈ A₀)
    {B₀ : Set (Fin d → ℤ)} (htile : IsLatticeTilingPair A₀ B₀)
    (ℓ : Fin d → ℤ) (hℓ : ℓ ∈ AddSubgroup.closure (A₀ : Set (Fin d → ℤ)))
    (x : Fin d → ℤ) :
    x + (p : ℤ) • ℓ ∈ B₀ ↔ x ∈ B₀ := by
  induction hℓ using AddSubgroup.closure_induction generalizing x with
  | mem a ha => exact periodic_along_generators hp A₀ hcard h0 htile x ha
  | zero => simp
  | add u v _ _ ihu ihv =>
    rw [smul_add, ← add_assoc, ihv (x + (p : ℤ) • u), ihu x]
  | neg u _ ihu =>
    rw [smul_neg]
    have h1 := ihu (x + -((p : ℤ) • u))
    simpa [neg_add_cancel_right] using h1.symm

private lemma exists_complement_subgroup_finite_index {d : ℕ}
    (L : AddSubgroup (Fin d → ℤ)) :
    ∃ K : AddSubgroup (Fin d → ℤ),
      L ⊓ K = ⊥ ∧ ∃ M : ℕ, 0 < M ∧ ∀ x : Fin d → ℤ, (M : ℤ) • x ∈ L ⊔ K := by
  classical
  let castQ : (Fin d → ℤ) →+ (Fin d → ℚ) :=
    { toFun := fun x i ↦ (x i : ℚ)
      map_zero' := by ext i; simp
      map_add' := fun x y ↦ by ext i; simp }
  have hcastQ_inj : Function.Injective castQ := by
    intro x y h
    ext i
    exact Int.cast_injective (congrFun h i)
  let V : Submodule ℚ (Fin d → ℚ) :=
    Submodule.span ℚ (castQ '' (L : Set (Fin d → ℤ)))
  obtain ⟨W, hVW⟩ := Submodule.exists_isCompl V
  let K : AddSubgroup (Fin d → ℤ) := AddSubgroup.comap castQ W.toAddSubgroup
  refine ⟨K, ?_, ?_⟩
  · rw [eq_bot_iff]
    rintro x ⟨hxL, hxK⟩
    have hxV : castQ x ∈ V := Submodule.subset_span ⟨x, hxL, rfl⟩
    have hxW : castQ x ∈ W := hxK
    have hxVW : castQ x ∈ V ⊓ W := ⟨hxV, hxW⟩
    rw [hVW.inf_eq_bot, Submodule.mem_bot] at hxVW
    exact hcastQ_inj (hxVW.trans (map_zero castQ).symm)
  · have hcoord : ∀ i : Fin d, ∃ D : ℕ, 0 < D ∧
        (D : ℤ) • (Pi.single i (1 : ℤ) : Fin d → ℤ) ∈ L ⊔ K := by
      intro i
      let ei : Fin d → ℤ := Pi.single i 1
      have hei_top : castQ ei ∈ V ⊔ W := hVW.sup_eq_top ▸ Submodule.mem_top
      rcases Submodule.mem_sup.mp hei_top with ⟨v, hv, w, hw, hvw⟩
      rw [Submodule.mem_span_image_iff_exists_fun] at hv
      rcases hv with ⟨S, hSL, c, rfl⟩
      let D : ℕ := ∏ ℓ : S, (c ℓ).den
      have hD_pos : 0 < D := Finset.prod_pos fun ℓ _ ↦ (c ℓ).pos
      let z : S → ℤ := fun ℓ ↦ (c ℓ).num * ((D / (c ℓ).den : ℕ) : ℤ)
      have hz_eq : ∀ ℓ : S, (z ℓ : ℚ) = (D : ℚ) * c ℓ := by
        intro ℓ
        have hdvd : (c ℓ).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ ℓ)
        have hden_ne : ((c ℓ).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (c ℓ).den_nz
        simp only [z, Int.cast_mul, Int.cast_natCast, Nat.cast_div hdvd hden_ne]
        have hrat : (c ℓ) = ((c ℓ).num : ℚ) / ((c ℓ).den : ℚ) := (Rat.num_div_den (c ℓ)).symm
        conv_rhs => rw [hrat]
        ring
      let ℓ_sum : Fin d → ℤ := ∑ ℓ : S, z ℓ • ℓ.1
      have hℓ_mem : ℓ_sum ∈ L :=
        AddSubgroup.sum_mem L fun ℓ _ ↦ AddSubgroup.zsmul_mem L (hSL ℓ.2) (z ℓ)
      have hcast_ℓ : castQ ℓ_sum = (D : ℚ) • ∑ ℓ : S, c ℓ • castQ ℓ.1 := by
        simp only [ℓ_sum, map_sum, map_zsmul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul, hz_eq ℓ]
      let k_elt : Fin d → ℤ := (D : ℤ) • ei - ℓ_sum
      have hk_mem : k_elt ∈ K := by
        change castQ k_elt ∈ W
        have hcast_k : castQ k_elt = (D : ℚ) • w := by
          simp only [k_elt, map_sub, map_zsmul, hcast_ℓ]
          have hDei : (D : ℤ) • castQ ei = (D : ℚ) • castQ ei :=
            (Int.cast_smul_eq_zsmul ℚ (D : ℤ) (castQ ei)).symm
          rw [hDei, ← hvw, smul_add, add_sub_cancel_left]
        rw [hcast_k]
        exact W.smul_mem (D : ℚ) hw
      refine ⟨D, hD_pos, ?_⟩
      have hdecomp : (D : ℤ) • ei = ℓ_sum + k_elt := by simp [k_elt]
      rw [hdecomp]
      exact AddSubgroup.add_mem_sup hℓ_mem hk_mem
    choose D hD_pos hD_mem using hcoord
    let M : ℕ := ∏ i : Fin d, D i
    have hM_pos : 0 < M := Finset.prod_pos fun i _ ↦ hD_pos i
    refine ⟨M, hM_pos, fun x ↦ ?_⟩
    have hx_decomp : x = ∑ i : Fin d, (x i) • (Pi.single i (1 : ℤ) : Fin d → ℤ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hx_smul :
        (M : ℤ) • x = ∑ i : Fin d, (M : ℤ) • (x i) • (Pi.single i (1 : ℤ) : Fin d → ℤ) := by
      conv_lhs => rw [hx_decomp]
      rw [Finset.smul_sum]
    rw [hx_smul]
    refine AddSubgroup.sum_mem (L ⊔ K) fun i _ ↦ ?_
    obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem D (Finset.mem_univ i)
    have hM_eq : (M : ℤ) • (x i) • (Pi.single i (1 : ℤ) : Fin d → ℤ) =
        ((x i) * (q : ℤ)) • ((D i : ℤ) • (Pi.single i (1 : ℤ) : Fin d → ℤ)) := by
      dsimp only [M]
      rw [hq, Nat.cast_mul, ← mul_smul, ← mul_smul]
      congr 1
      ring
    rw [hM_eq]
    exact AddSubgroup.zsmul_mem (L ⊔ K) (hD_mem i) _

private lemma finite_quotient_of_nsmul_mem {d M : ℕ} (hM : 0 < M)
    (H : AddSubgroup (Fin d → ℤ)) (hH : ∀ x : Fin d → ℤ, (M : ℤ) • x ∈ H) :
    Finite ((Fin d → ℤ) ⧸ H) := by
  let R : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun _ : Fin d ↦ Finset.Ico (0 : ℤ) (M : ℤ)
  let φ : R → (Fin d → ℤ) ⧸ H := fun r ↦ QuotientAddGroup.mk r.1
  refine Finite.of_surjective φ ?_
  intro q
  induction q using QuotientAddGroup.induction_on with
  | H x =>
    let r : Fin d → ℤ := fun i ↦ x i % (M : ℤ)
    have hr_mem : r ∈ R := by
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_Ico]
      have hMZ : (0 : ℤ) < M := Nat.cast_pos.mpr hM
      exact ⟨Int.emod_nonneg (x i) hMZ.ne', Int.emod_lt_of_pos (x i) hMZ⟩
    refine ⟨⟨r, hr_mem⟩, ?_⟩
    symm
    rw [QuotientAddGroup.eq]
    have hdiff : -x + r = (M : ℤ) • (fun i ↦ -(x i / (M : ℤ))) := by
      ext i
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, zsmul_eq_mul, r]
      have hdiv := Int.mul_ediv_add_emod (x i) (M : ℤ)
      calc -x i + x i % (M : ℤ)
          = -((M : ℤ) * (x i / (M : ℤ)) + x i % (M : ℤ)) + x i % (M : ℤ) := by rw [hdiv]
        _ = (M : ℤ) * -(x i / (M : ℤ)) := by ring
    rw [hdiff]
    exact hH _

end PeriodicityHelpers

/-- Periodicity reduction (`LmPeriodicity`): if $p$ is a prime number and $A \subset \mathbb{Z}^d$
with $|A| = p$ tiles $\mathbb{Z}^d$, then there exist $n \ge 1$ and $B' \subseteq \mathbb{Z}_n^d$
such that $\pi_n|_A$ is injective and $\pi_n(A) \oplus B' = \mathbb{Z}_n^d$. -/
theorem lmPeriodicity {d p : ℕ} (hp : Nat.Prime p)
    (A : Finset (Fin d → ℤ)) (hcard : A.card = p)
    {B : Set (Fin d → ℤ)} (htile : IsLatticeTilingPair A B) :
    ∃ n : ℕ, 0 < n ∧ ∃ B' : Finset (Fin d → ZMod n),
      Set.InjOn (projMod n) (A : Set (Fin d → ℤ)) ∧
      IsTorusTilingPair (A.image (projMod n)) B' := by
  classical
  have hA_ne : A.Nonempty := Finset.card_pos.mp (hcard ▸ hp.pos)
  obtain ⟨a₀, ha₀⟩ := hA_ne
  let A₀ : Finset (Fin d → ℤ) := A.image (· - a₀)
  let B₀ : Set (Fin d → ℤ) := (fun b ↦ b + a₀) '' B
  have hcard₀ : A₀.card = p := by
    rw [Finset.card_image_of_injective A (sub_left_injective (b := a₀)), hcard]
  have h0_mem : (0 : Fin d → ℤ) ∈ A₀ :=
    Finset.mem_image.mpr ⟨a₀, ha₀, sub_self a₀⟩
  have htile₀ : IsLatticeTilingPair A₀ B₀ := by
    refine AddSubgroup.isComplement_iff_existsUnique.mpr fun x ↦ ?_
    obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab, huniq⟩ :=
      AddSubgroup.isComplement_iff_existsUnique.mp htile x
    have hab0 : (a - a₀) + (b + a₀) = x := by rw [← hab]; abel
    refine ⟨⟨⟨a - a₀, Finset.mem_image_of_mem _ ha⟩, ⟨b + a₀, b, hb, rfl⟩⟩, hab0, ?_⟩
    rintro ⟨⟨a₁', ha₁'⟩, ⟨b₁', b₁, hb₁, rfl⟩⟩ hab₁
    rcases Finset.mem_image.mp ha₁' with ⟨a₁, ha₁, rfl⟩
    dsimp only at hab₁
    have hab₁' : a₁ + b₁ = x := by rw [← hab₁]; abel
    have h1 : (⟨⟨a, ha⟩, ⟨b, hb⟩⟩ : A × B) = ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ :=
      (huniq _ hab).trans (huniq _ hab₁').symm
    have ha_eq : a = a₁ := congrArg (fun q : A × B ↦ q.1.1) h1
    have hb_eq : b = b₁ := congrArg (fun q : A × B ↦ q.2.1) h1
    subst ha_eq; subst hb_eq; rfl
  let L : AddSubgroup (Fin d → ℤ) := AddSubgroup.closure (A₀ : Set (Fin d → ℤ))
  have hA₀_sub_L : ∀ a ∈ A₀, a ∈ L := fun a ha ↦ AddSubgroup.subset_closure ha
  obtain ⟨K, hLK_disj, M, hM_pos, hM_mem⟩ := exists_complement_subgroup_finite_index L
  have hLK_unique : ∀ {ℓ₁ ℓ₂ k₁ k₂ : Fin d → ℤ},
      ℓ₁ ∈ L → ℓ₂ ∈ L → k₁ ∈ K → k₂ ∈ K → ℓ₁ + k₁ = ℓ₂ + k₂ → ℓ₁ = ℓ₂ ∧ k₁ = k₂ := by
    intro ℓ₁ ℓ₂ k₁ k₂ hℓ₁ hℓ₂ hk₁ hk₂ heq
    have hmem : ℓ₁ - ℓ₂ ∈ L ⊓ K := by
      refine ⟨L.sub_mem hℓ₁ hℓ₂, ?_⟩
      have hsub : ℓ₁ - ℓ₂ = k₂ - k₁ := by
        ext i
        have hi := congrFun heq i
        simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢
        linarith
      rw [hsub]
      exact K.sub_mem hk₂ hk₁
    rw [hLK_disj, AddSubgroup.mem_bot, sub_eq_zero] at hmem
    subst hmem
    exact ⟨rfl, add_left_cancel heq⟩
  let B₁ : Set (Fin d → ℤ) := {z | ∃ ℓ ∈ L, ∃ k ∈ K, ℓ ∈ B₀ ∧ z = ℓ + k}
  have hB₁_tile : ∀ z ∈ L ⊔ K, ∃! q : A₀ × B₁, q.1.1 + q.2.1 = z := by
    intro z hz
    rcases AddSubgroup.mem_sup.mp hz with ⟨ℓ, hℓ, k, hk, rfl⟩
    obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab, huniq₀⟩ :=
      AddSubgroup.isComplement_iff_existsUnique.mp htile₀ ℓ
    dsimp only at hab
    have hb_mem_L : b ∈ L := by
      have hb_eq : b = ℓ - a := eq_sub_of_add_eq' hab
      rw [hb_eq]
      exact L.sub_mem hℓ (hA₀_sub_L a ha)
    refine ⟨⟨⟨a, ha⟩, ⟨b + k, b, hb_mem_L, k, hk, hb, rfl⟩⟩,
      by dsimp only; rw [← hab]; abel, ?_⟩
    rintro ⟨⟨a₁, ha₁⟩, ⟨z₁, ℓ₁, hℓ₁, k₁, hk₁, hb₁, rfl⟩⟩ hab₁
    dsimp only at hab₁
    have ha₁_L : a₁ ∈ L := hA₀_sub_L a₁ ha₁
    have heq_lk : ℓ + k = (a₁ + ℓ₁) + k₁ := by
      rw [← hab₁]
      abel
    rcases hLK_unique hℓ (L.add_mem ha₁_L hℓ₁) hk hk₁ heq_lk with ⟨hℓ_eq, hk_eq⟩
    have h1 : (⟨⟨a, ha⟩, ⟨b, hb⟩⟩ : A₀ × B₀) = ⟨⟨a₁, ha₁⟩, ⟨ℓ₁, hb₁⟩⟩ :=
      (huniq₀ _ hab).trans (huniq₀ _ hℓ_eq.symm).symm
    have ha_eq : a = a₁ := congrArg (fun q : A₀ × B₀ ↦ q.1.1) h1
    have hb_eq : b = ℓ₁ := congrArg (fun q : A₀ × B₀ ↦ q.2.1) h1
    subst ha_eq; subst hb_eq; subst hk_eq; rfl
  have hB₁_per : ∀ (z : Fin d → ℤ) {ℓ k : Fin d → ℤ},
      ℓ ∈ L → k ∈ K → (z + ((p : ℤ) • ℓ + k) ∈ B₁ ↔ z ∈ B₁) := by
    intro z ℓ k hℓ hk
    constructor
    · rintro ⟨ℓ', hℓ', k', hk', hB₀', hzeq⟩
      have hz_eq : z = (ℓ' - (p : ℤ) • ℓ) + (k' - k) := by
        ext i
        have hi := congrFun hzeq i
        simp only [Pi.add_apply, Pi.sub_apply, zsmul_eq_mul] at hi ⊢
        linarith
      refine ⟨ℓ' - (p : ℤ) • ℓ, L.sub_mem hℓ' (L.zsmul_mem hℓ (p : ℤ)),
        k' - k, K.sub_mem hk' hk, ?_, hz_eq⟩
      have hper := periodic_along_closure hp A₀ hcard₀ h0_mem htile₀ (-ℓ) (L.neg_mem hℓ) ℓ'
      rw [smul_neg, ← sub_eq_add_neg] at hper
      exact hper.mpr hB₀'
    · rintro ⟨ℓ', hℓ', k', hk', hB₀', rfl⟩
      refine ⟨ℓ' + (p : ℤ) • ℓ, L.add_mem hℓ' (L.zsmul_mem hℓ (p : ℤ)),
        k' + k, K.add_mem hk' hk, ?_, (add_add_add_comm ℓ' ((p : ℤ) • ℓ) k' k).symm⟩
      exact (periodic_along_closure hp A₀ hcard₀ h0_mem htile₀ ℓ hℓ ℓ').mpr hB₀'
  let H : AddSubgroup (Fin d → ℤ) := L ⊔ K
  have hfinQ : Finite ((Fin d → ℤ) ⧸ H) := finite_quotient_of_nsmul_mem hM_pos H hM_mem
  let B_per : Set (Fin d → ℤ) :=
    {y | ∃ b₁ ∈ B₁, ∃ q : (Fin d → ℤ) ⧸ H, y = b₁ + Quotient.out q}
  have hB_per_tile : IsLatticeTilingPair A₀ B_per := by
    refine AddSubgroup.isComplement_iff_existsUnique.mpr fun x ↦ ?_
    let q : (Fin d → ℤ) ⧸ H := QuotientAddGroup.mk x
    have hx_sub_H : x - Quotient.out q ∈ H := by
      rw [← neg_add_eq_sub, ← QuotientAddGroup.eq]
      exact Quotient.out_eq q
    obtain ⟨⟨⟨a, ha⟩, ⟨b₁, hb₁⟩⟩, hab₁, huniq₁⟩ := hB₁_tile (x - Quotient.out q) hx_sub_H
    refine ⟨⟨⟨a, ha⟩, ⟨b₁ + Quotient.out q, b₁, hb₁, q, rfl⟩⟩,
      by dsimp only; rw [← add_assoc, hab₁, sub_add_cancel], ?_⟩
    rintro ⟨⟨a₁, ha₁⟩, ⟨y₁, b₁', hb₁', q₁, rfl⟩⟩ hab_y
    dsimp only at hab_y
    have ha₁_H : a₁ ∈ H := AddSubgroup.mem_sup_left (hA₀_sub_L a₁ ha₁)
    have hb₁'_H : b₁' ∈ H := by
      rcases hb₁' with ⟨ℓ', hℓ', k', hk', _, rfl⟩
      exact AddSubgroup.add_mem_sup hℓ' hk'
    have hq_eq : q = q₁ := by
      have hmk1 : (QuotientAddGroup.mk (a₁ + b₁') : (Fin d → ℤ) ⧸ H) = 0 :=
        (QuotientAddGroup.eq_zero_iff _).mpr (H.add_mem ha₁_H hb₁'_H)
      have hmk2 : (QuotientAddGroup.mk (a₁ + (b₁' + Quotient.out q₁)) : (Fin d → ℤ) ⧸ H) =
          QuotientAddGroup.mk (Quotient.out q₁) := by
        rw [← add_assoc, QuotientAddGroup.mk_add, hmk1, zero_add]
      rw [hab_y] at hmk2
      exact hmk2.trans (Quotient.out_eq q₁)
    subst hq_eq
    have hab₁' : a₁ + b₁' = x - Quotient.out q :=
      eq_sub_of_add_eq (by rw [← hab_y, add_assoc])
    have h1 : (⟨⟨a, ha⟩, ⟨b₁, hb₁⟩⟩ : A₀ × B₁) = ⟨⟨a₁, ha₁⟩, ⟨b₁', hb₁'⟩⟩ :=
      (huniq₁ _ hab₁).trans (huniq₁ _ hab₁').symm
    have ha_eq : a = a₁ := congrArg (fun p : A₀ × B₁ ↦ p.1.1) h1
    have hb_eq : b₁ = b₁' := congrArg (fun p : A₀ × B₁ ↦ p.2.1) h1
    subst ha_eq; subst hb_eq; rfl
  let N₀ : ℕ := p * M
  have hN₀_pos : 0 < N₀ := mul_pos hp.pos hM_pos
  have hB_per_N₀ : ∀ y z : Fin d → ℤ, y + (N₀ : ℤ) • z ∈ B_per ↔ y ∈ B_per := by
    have hdir : ∀ y z : Fin d → ℤ, y ∈ B_per → y + (N₀ : ℤ) • z ∈ B_per := by
      rintro y z ⟨b₁, hb₁, q, rfl⟩
      rcases AddSubgroup.mem_sup.mp (hM_mem z) with ⟨ℓ, hℓ, k, hk, hMz⟩
      have hN₀z : (N₀ : ℤ) • z = (p : ℤ) • ℓ + (p : ℤ) • k := by
        calc (N₀ : ℤ) • z = ((p : ℤ) * (M : ℤ)) • z := by simp [N₀]
          _ = (p : ℤ) • ((M : ℤ) • z) := mul_smul (p : ℤ) (M : ℤ) z
          _ = (p : ℤ) • (ℓ + k) := by rw [← hMz]
          _ = (p : ℤ) • ℓ + (p : ℤ) • k := smul_add (p : ℤ) ℓ k
      refine ⟨b₁ + ((p : ℤ) • ℓ + (p : ℤ) • k), ?_, q,
        by rw [hN₀z, add_right_comm]⟩
      exact (hB₁_per b₁ hℓ (K.zsmul_mem hk (p : ℤ))).mpr hb₁
    intro y z
    refine ⟨fun h ↦ ?_, hdir y z⟩
    have h2 := hdir (y + (N₀ : ℤ) • z) (-z) h
    simpa [smul_neg] using h2
  let B_final : Set (Fin d → ℤ) := (fun y ↦ y - a₀) '' B_per
  have htile_final : IsLatticeTilingPair A B_final := by
    refine AddSubgroup.isComplement_iff_existsUnique.mpr fun x ↦ ?_
    obtain ⟨⟨⟨a', ha'⟩, ⟨y, hy⟩⟩, hay, huniq⟩ :=
      AddSubgroup.isComplement_iff_existsUnique.mp hB_per_tile x
    rcases Finset.mem_image.mp ha' with ⟨a, ha, rfl⟩
    dsimp only at hay
    have hay0 : a + (y - a₀) = x := by
      calc a + (y - a₀) = (a + y) - a₀ := (add_sub_assoc a y a₀).symm
        _ = (a - a₀) + y := (sub_add_eq_add_sub a a₀ y).symm
        _ = x := hay
    refine ⟨⟨⟨a, ha⟩, ⟨y - a₀, y, hy, rfl⟩⟩, hay0, ?_⟩
    rintro ⟨⟨a₁, ha₁⟩, ⟨y₁', y₁, hy₁, rfl⟩⟩ hay₁
    dsimp only at hay₁
    have hay₁' : (a₁ - a₀) + y₁ = x := by
      calc (a₁ - a₀) + y₁ = (a₁ + y₁) - a₀ := sub_add_eq_add_sub a₁ a₀ y₁
        _ = a₁ + (y₁ - a₀) := add_sub_assoc a₁ y₁ a₀
        _ = x := hay₁
    have h1 : (⟨⟨a - a₀, Finset.mem_image_of_mem _ ha⟩, ⟨y, hy⟩⟩ : A₀ × B_per) =
        ⟨⟨a₁ - a₀, Finset.mem_image_of_mem _ ha₁⟩, ⟨y₁, hy₁⟩⟩ :=
      (huniq _ hay).trans (huniq _ hay₁').symm
    have ha_eq : a = a₁ :=
      sub_left_injective (b := a₀) (congrArg (fun q : A₀ × B_per ↦ q.1.1) h1)
    have hy_eq : y = y₁ := congrArg (fun q : A₀ × B_per ↦ q.2.1) h1
    subst ha_eq; subst hy_eq; rfl
  have hB_final_N₀ : ∀ y z : Fin d → ℤ, y + (N₀ : ℤ) • z ∈ B_final ↔ y ∈ B_final := by
    intro y z
    constructor
    · rintro ⟨w, hw, hwy⟩
      dsimp only at hwy
      refine ⟨w - (N₀ : ℤ) • z, ?_, ?_⟩
      · have h := (hB_per_N₀ w (-z)).mpr hw
        simpa [smul_neg, sub_eq_add_neg] using h
      · dsimp only
        rw [sub_right_comm, hwy, add_sub_cancel_right]
    · rintro ⟨w, hw, rfl⟩
      refine ⟨w + (N₀ : ℤ) • z, (hB_per_N₀ w z).mpr hw, ?_⟩
      dsimp only
      exact add_sub_right_comm w ((N₀ : ℤ) • z) a₀
  let q_sep : ℕ := 1 + ∑ a₁ ∈ A, ∑ a₂ ∈ A, ∑ i : Fin d, (a₁ i - a₂ i).natAbs
  have hq_pos : 0 < q_sep := by omega
  let n : ℕ := N₀ * q_sep
  have hn_pos : 0 < n := mul_pos hN₀_pos hq_pos
  have : NeZero n := ⟨hn_pos.ne'⟩
  have hB_final_n : ∀ y z : Fin d → ℤ, y + (n : ℤ) • z ∈ B_final ↔ y ∈ B_final := by
    intro y z
    have hnz : (n : ℤ) • z = (N₀ : ℤ) • ((q_sep : ℤ) • z) := by
      simp only [n]
      rw [Nat.cast_mul, mul_smul]
    rw [hnz]
    exact hB_final_N₀ y ((q_sep : ℤ) • z)
  have hinj : Set.InjOn (projMod n) (A : Set (Fin d → ℤ)) := by
    intro a₁ ha₁ a₂ ha₂ hmod
    by_contra hne
    have hex : ∃ i : Fin d, a₁ i ≠ a₂ i := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    rcases hex with ⟨i, hi⟩
    have hmod_i : ((a₁ i - a₂ i : ℤ) : ZMod n) = 0 := by
      have hi' := congrFun hmod i
      simp only [projMod_apply] at hi'
      push_cast
      exact sub_eq_zero.mpr hi'
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hmod_i
    have hdvd_nat : n ∣ (a₁ i - a₂ i).natAbs := Int.ofNat_dvd_left.mp hmod_i
    have habs_pos : 0 < (a₁ i - a₂ i).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hi)
    have hle_n : n ≤ (a₁ i - a₂ i).natAbs := Nat.le_of_dvd habs_pos hdvd_nat
    have hlt_q : (a₁ i - a₂ i).natAbs < q_sep := by
      have h1 : (a₁ i - a₂ i).natAbs ≤ ∑ j : Fin d, (a₁ j - a₂ j).natAbs :=
        Finset.single_le_sum (fun j _ ↦ Nat.zero_le ((a₁ j - a₂ j).natAbs)) (Finset.mem_univ i)
      have h2 : (∑ j : Fin d, (a₁ j - a₂ j).natAbs) ≤
          ∑ b₂ ∈ A, ∑ j : Fin d, (a₁ j - b₂ j).natAbs :=
        Finset.single_le_sum
          (fun b₂ _ ↦ Nat.zero_le (∑ j : Fin d, (a₁ j - b₂ j).natAbs)) ha₂
      have h3 : (∑ b₂ ∈ A, ∑ j : Fin d, (a₁ j - b₂ j).natAbs) ≤
          ∑ b₁ ∈ A, ∑ b₂ ∈ A, ∑ j : Fin d, (b₁ j - b₂ j).natAbs :=
        Finset.single_le_sum
          (fun b₁ _ ↦ Nat.zero_le (∑ b₂ ∈ A, ∑ j : Fin d, (b₁ j - b₂ j).natAbs)) ha₁
      omega
    have hq_le_n : q_sep ≤ n := Nat.le_mul_of_pos_left q_sep hN₀_pos
    omega
  let B' : Finset (Fin d → ZMod n) :=
    Finset.univ.filter fun u ↦ ∃ b ∈ B_final, projMod n b = u
  refine ⟨n, hn_pos, B', hinj, AddSubgroup.isComplement_iff_existsUnique.mpr fun xBar ↦ ?_⟩
  have hxBar : ∃ x : Fin d → ℤ, projMod n x = xBar :=
    ⟨fun i ↦ (xBar i).val, funext fun i ↦ by simp [projMod_apply]⟩
  obtain ⟨x, rfl⟩ := hxBar
  obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab, huniq⟩ :=
    AddSubgroup.isComplement_iff_existsUnique.mp htile_final x
  dsimp only at hab
  have hb' : projMod n b ∈ B' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, hb, rfl⟩
  refine ⟨⟨⟨projMod n a, Finset.mem_image_of_mem _ ha⟩, ⟨projMod n b, hb'⟩⟩, ?_, ?_⟩
  · dsimp only
    rw [← projModHom_apply n d, ← projModHom_apply n d, ← projModHom_apply n d,
      ← map_add (projModHom n d), hab]
  · rintro ⟨⟨a₁', ha₁'⟩, ⟨b₁', hb₁'⟩⟩ hab₁
    dsimp only at hab₁
    rcases Finset.mem_image.mp ha₁' with ⟨a₁, ha₁, rfl⟩
    rcases (Finset.mem_filter.mp hb₁').2 with ⟨b₁, hb₁, rfl⟩
    have hmod_eq : projMod n (a₁ + b₁) = projMod n (a + b) := by
      rw [← projModHom_apply n d, map_add (projModHom n d), projModHom_apply, projModHom_apply,
        hab₁, hab]
    have hdiff_dvd : ∀ i : Fin d, (n : ℤ) ∣ (a + b) i - (a₁ + b₁) i := by
      intro i
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hi := congrFun hmod_eq i
      simp only [projMod_apply] at hi
      push_cast
      exact sub_eq_zero.mpr hi.symm
    choose z hz using hdiff_dvd
    have hab_eq : a + b = a₁ + (b₁ + (n : ℤ) • z) := by
      ext i
      have hi := hz i
      have hzi : ((n : ℤ) • z) i = (n : ℤ) * z i := rfl
      simp only [Pi.add_apply] at hi ⊢
      rw [hzi]
      linarith
    have hb₁_shift : b₁ + (n : ℤ) • z ∈ B_final := (hB_final_n b₁ z).mpr hb₁
    have h1 : (⟨⟨a, ha⟩, ⟨b, hb⟩⟩ : A × B_final) =
        ⟨⟨a₁, ha₁⟩, ⟨b₁ + (n : ℤ) • z, hb₁_shift⟩⟩ :=
      (huniq _ hab).trans (huniq _ (hab_eq.symm.trans hab)).symm
    have ha_eq : a = a₁ := congrArg (fun p : A × B_final ↦ p.1.1) h1
    have hb_eq : b = b₁ + (n : ℤ) • z := congrArg (fun p : A × B_final ↦ p.2.1) h1
    subst ha_eq
    have hb_mod : projMod n b = projMod n b₁ := by
      rw [hb_eq]
      ext i
      have hzi : ((n : ℤ) • z) i = (n : ℤ) * z i := rfl
      simp only [projMod_apply, Pi.add_apply]
      rw [hzi, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]
    exact Prod.ext rfl (Subtype.ext hb_mod.symm)

end Papers.arxiv_2509_23752
