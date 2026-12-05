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
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic
import Papers.arxiv_2511_00433.GeneralPoset

/-!
# Section 4: Open Problems, $\mathrm{AutCl}'(G)$, and the Heisenberg Conjecture

This module formalizes the Section 4 constructions and open problems of `arXiv:2511.00433`:

1. The $5$-element poset order and bounded-order API on `HeisFig9Poset` (Figure 9).
2. The upper-unitriangular $3 \times 3$ matrix realization of $\mathrm{Heis}(\mathbb{Z}_p)$.
3. The open conjecture `HeisAutClConjecture` asserting
   $\mathrm{AutCl}(\mathrm{Heis}(\mathbb{Z}_p)) \simeq_o \mathrm{HeisFig9Poset}$ for odd primes $p$
   (Problem 4).
4. The autoprojectivity equivalence `ProjRel` and poset `AutCl' G` induced by
   $\mathrm{Aut}(L(G))$, together with the canonical order-preserving surjection
   `AutCl.toAutCl' : AutCl G →o AutCl' G` (Problem 3).
5. Unconditional non-degenerate witnesses covering `HeisFig9Poset`, Problem 2
   ($\mathrm{AutCl}(\mathbb{Z}_2) \simeq_o \mathrm{AutCl}(\mathbb{Z}_3)$), and Problem 3
   (separation of `AutRel` and `ProjRel` on $\mathbb{Z}_6$).

## Source correspondence

* `main.tex` (`arXiv:2511.00433`):
  * Section 4, Problem 2: non-isomorphic $\mathbb{Z}_2, \mathbb{Z}_3$ with isomorphic `AutCl`.
  * Section 4, Problem 3: `ProjRel`, `AutCl'`, `AutCl.toAutCl'`, and $\mathbb{Z}_6$ witness.
  * Section 4, Problem 4 and Figure 9: `HeisFig9Poset`, `heisenbergZModMulEquivUpperUnitriangular`,
    and `HeisAutClConjecture`.
-/

@[expose] public section

namespace Papers.arxiv_2511_00433

/-! ### 1. Figure 9 Poset API and Heisenberg Matrix Realization -/

namespace HeisFig9Poset

/-- Ordering relation on `HeisFig9Poset`: $0 \le x \le 4$ for all $x$, $1 \le 3$, $2 \le 3$,
reflexive, with $1$ and $2$ incomparable. -/
def le (x y : HeisFig9Poset) : Prop :=
  x = y ∨ x.val = 0 ∨ y.val = 4 ∨ (x.val = 1 ∧ y.val = 3) ∨ (x.val = 2 ∧ y.val = 3)

instance instDecidableLe (x y : HeisFig9Poset) : Decidable (le x y) := by
  unfold le; infer_instance

instance instPartialOrder : PartialOrder HeisFig9Poset where
  le := le
  le_refl _ := Or.inl rfl
  le_trans := fun ⟨x⟩ ⟨y⟩ ⟨z⟩ hxy hyz ↦ by
    fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all [le]
  le_antisymm := fun ⟨x⟩ ⟨y⟩ hxy hyx ↦ by
    fin_cases x <;> fin_cases y <;> simp_all [le]

instance instBoundedOrder : BoundedOrder HeisFig9Poset where
  bot := ⟨0⟩
  bot_le _ := Or.inr (Or.inl rfl)
  top := ⟨4⟩
  le_top _ := Or.inr (Or.inr (Or.inl rfl))

/-- `HeisFig9Poset` has cardinality $5$. -/
theorem natCard_eq : Nat.card HeisFig9Poset = 5 := by
  rw [Nat.card_congr (⟨HeisFig9Poset.val, HeisFig9Poset.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
    HeisFig9Poset ≃ Fin 5), Nat.card_fin]

/-- `HeisFig9Poset` is not a chain: the two atoms `⟨1⟩` and `⟨2⟩` are incomparable. -/
theorem not_total_le : ¬ Std.Total (· ≤ · : HeisFig9Poset → HeisFig9Poset → Prop) := by
  intro htot; rcases htot.total ⟨1⟩ ⟨2⟩ with h | h <;> simp [LE.le, le] at h

end HeisFig9Poset

/-- Group homomorphism embedding $\mathrm{Heis}(\mathbb{Z}_p)$ into
$\mathrm{GL}_3(\mathbb{Z}_p)$ as upper-unitriangular $3 \times 3$ matrices. -/
noncomputable def heisenbergZModToGL (p : ℕ) :
    TauCeti.HeisenbergGroup (ZMod p) →* Matrix.GeneralLinearGroup (Fin 3) (ZMod p) :=
  MonoidHom.toHomUnits (TauCeti.HeisenbergGroup.toMatrix (R := ZMod p))

/-- `heisenbergZModToGL` is injective. -/
theorem heisenbergZModToGL_injective (p : ℕ) :
    Function.Injective (heisenbergZModToGL p) :=
  fun _ _ h ↦ TauCeti.HeisenbergGroup.toMatrix_injective (congrArg Units.val h)

/-- Multiplicative isomorphism between `TauCeti.HeisenbergGroup (ZMod p)` and the subgroup of
upper-unitriangular $3 \times 3$ matrices in $\mathrm{GL}_3(\mathbb{Z}_p)$. -/
noncomputable def heisenbergZModMulEquivUpperUnitriangular (p : ℕ) :
    TauCeti.HeisenbergGroup (ZMod p) ≃* (heisenbergZModToGL p).range :=
  MonoidHom.ofInjective (heisenbergZModToGL_injective p)

/-- Membership in `(heisenbergZModToGL p).range` characterizes upper-unitriangular $3 \times 3$
matrices over $\mathbb{Z}/p\mathbb{Z}$. -/
theorem mem_heisenbergZModToGL_range_iff (p : ℕ)
    (M : Matrix.GeneralLinearGroup (Fin 3) (ZMod p)) :
    M ∈ (heisenbergZModToGL p).range ↔
      (M : Matrix (Fin 3) (Fin 3) (ZMod p)) 0 0 = 1 ∧
      (M : Matrix (Fin 3) (Fin 3) (ZMod p)) 1 0 = 0 ∧
      (M : Matrix (Fin 3) (Fin 3) (ZMod p)) 1 1 = 1 ∧
      (M : Matrix (Fin 3) (Fin 3) (ZMod p)) 2 0 = 0 ∧
      (M : Matrix (Fin 3) (Fin 3) (ZMod p)) 2 1 = 0 ∧
      (M : Matrix (Fin 3) (Fin 3) (ZMod p)) 2 2 = 1 := by
  constructor
  · rintro ⟨g, rfl⟩
    simp [heisenbergZModToGL, TauCeti.HeisenbergGroup.toMatrix_apply]
  · rintro ⟨h00, h10, h11, h20, h21, h22⟩
    refine ⟨⟨(M : Matrix (Fin 3) (Fin 3) (ZMod p)) 0 1,
      (M : Matrix (Fin 3) (Fin 3) (ZMod p)) 1 2,
      (M : Matrix (Fin 3) (Fin 3) (ZMod p)) 0 2⟩, Units.ext ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [heisenbergZModToGL, TauCeti.HeisenbergGroup.toMatrix_apply,
        h00, h10, h11, h20, h21, h22]

/-- Open conjecture stating that for every odd prime $p$, the poset
$\mathrm{AutCl}(\mathrm{Heis}(\mathbb{Z}_p))$ is order-isomorphic to `HeisFig9Poset`. -/
def HeisAutClConjecture : Prop := ∀ (p : ℕ) [Fact p.Prime], Odd p →
  Nonempty (AutCl (TauCeti.HeisenbergGroup (ZMod p)) ≃o HeisFig9Poset)

/-- Definitional unfolding of `HeisAutClConjecture`. -/
theorem heisAutClConjecture_def : HeisAutClConjecture = (∀ (p : ℕ) [Fact p.Prime], Odd p →
    Nonempty (AutCl (TauCeti.HeisenbergGroup (ZMod p)) ≃o HeisFig9Poset)) := rfl

/-! ### 2. Autoprojectivity Equivalence `ProjRel` and Poset $\mathrm{AutCl}'(G)$ -/

section AutClPrime

variable {G : Type*} [Group G]

/-- Two subgroups $H, K \le G$ are *autoprojectively equivalent* (`ProjRel H K`) if there exists
a lattice automorphism $f \in \mathrm{Aut}(L(G))$ such that $f(H) = K$. -/
def ProjRel (H K : Subgroup G) : Prop := ∃ f : Subgroup G ≃o Subgroup G, f H = K

/-- Definitional unfolding of `ProjRel`. -/
theorem projRel_def (H K : Subgroup G) :
    ProjRel H K = ∃ f : Subgroup G ≃o Subgroup G, f H = K := rfl

/-- Reflexivity of `ProjRel`. -/
theorem projRel_refl (H : Subgroup G) : ProjRel H H := ⟨OrderIso.refl _, rfl⟩

/-- Symmetry of `ProjRel`. -/
theorem projRel_symm {H K : Subgroup G} (h : ProjRel H K) : ProjRel K H := by
  rcases h with ⟨f, rfl⟩; exact ⟨f.symm, f.symm_apply_apply H⟩

/-- Transitivity of `ProjRel`. -/
theorem projRel_trans {H K L : Subgroup G} (h₁ : ProjRel H K) (h₂ : ProjRel K L) :
    ProjRel H L := by
  rcases h₁ with ⟨f₁, rfl⟩; rcases h₂ with ⟨f₂, rfl⟩; exact ⟨f₁.trans f₂, rfl⟩

end AutClPrime

/-- The setoid on `Subgroup G` induced by lattice automorphisms `Subgroup G ≃o Subgroup G`. -/
def projSetoid (G : Type*) [Group G] : Setoid (Subgroup G) where
  r := ProjRel
  iseqv := ⟨projRel_refl, projRel_symm, projRel_trans⟩

/-- The quotient $\mathrm{AutCl}'(G) = L(G) / \mathrm{Aut}(L(G))$ of autoprojectivity classes
of subgroups of $G$ (Section 4, Problem 3). -/
def AutCl' (G : Type*) [Group G] : Type _ := Quotient (projSetoid G)

section AutClPrimeOps

variable {G : Type*} [Group G]

/-- The canonical projection $H \mapsto [H]'$ from `Subgroup G` to `AutCl' G`. -/
def AutCl'.mk (H : Subgroup G) : AutCl' G := Quotient.mk (projSetoid G) H

/-- Equality of classes in `AutCl' G` is autoprojectivity equivalence of representatives. -/
@[simp, grind =]
theorem AutCl'.mk_eq_mk_iff {H K : Subgroup G} :
    AutCl'.mk H = AutCl'.mk K ↔ ProjRel H K := Quotient.eq''

/-- Auxiliary ordering predicate on representatives of `AutCl' G`. -/
def projLeAux (H K : Subgroup G) : Prop := ∃ f : Subgroup G ≃o Subgroup G, f H ≤ K

lemma projLeAux_congr {H₁ H₂ K₁ K₂ : Subgroup G}
    (hH : ProjRel H₁ H₂) (hK : ProjRel K₁ K₂) : projLeAux H₁ K₁ = projLeAux H₂ K₂ := by
  apply propext; constructor
  · rintro ⟨f, hf⟩; rcases hH with ⟨φ₁, rfl⟩; rcases hK with ⟨φ₂, rfl⟩
    refine ⟨φ₁.symm.trans (f.trans φ₂), ?_⟩
    simpa [OrderIso.trans_apply] using φ₂.monotone (by simpa [φ₁.symm_apply_apply] using hf)
  · rintro ⟨f, hf⟩; rcases hH with ⟨φ₁, rfl⟩; rcases hK with ⟨φ₂, rfl⟩
    refine ⟨φ₁.trans (f.trans φ₂.symm), ?_⟩
    have h1 : f (φ₁ H₁) ≤ φ₂ K₁ := hf
    simpa [OrderIso.trans_apply, φ₂.symm_apply_apply] using φ₂.symm.monotone h1

/-- The ordering relation $[H]' \lesssim' [K]'$ on `AutCl' G`. -/
def AutCl'.le : AutCl' G → AutCl' G → Prop :=
  Quotient.lift₂ projLeAux fun _ _ _ _ h₁ h₂ ↦ projLeAux_congr h₁ h₂

/-- Partial order structure on $\mathrm{AutCl}'(G)$ for any finite group $G$. -/
instance AutCl'.instPartialOrder [Finite G] : PartialOrder (AutCl' G) where
  le := AutCl'.le
  le_refl x := Quotient.inductionOn x fun _ ↦ ⟨OrderIso.refl _, le_rfl⟩
  le_trans x y z := Quotient.inductionOn₃ x y z fun _ _ _ ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ ↦
    ⟨f₁.trans f₂, (f₂.monotone hf₁).trans hf₂⟩
  le_antisymm x y := Quotient.inductionOn₂ x y fun H₁ H₂ ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ ↦ by
    apply Quotient.sound
    let φ : Subgroup G ≃o Subgroup G := f₁.trans f₂
    have hφ : φ H₁ ≤ H₁ := (f₂.monotone hf₁).trans hf₂
    have hmono : ∀ m : ℕ, (φ^[m]) H₁ ≤ H₁ := fun m ↦ by
      induction m with
      | zero => exact le_rfl
      | succ m ih => exact (Function.iterate_succ_apply' φ m H₁ ▸ φ.monotone ih).trans hφ
    have : Finite (Subgroup G) :=
      Finite.of_injective (fun H : Subgroup G ↦ (H : Set G)) SetLike.coe_injective
    let _ : Fintype (Subgroup G) := Fintype.ofFinite _
    obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (Fintype.card (Subgroup G) + 1) ↦ (φ^[i.1]) H₁) (by simp)
    have hex_k : ∃ k : ℕ, 1 ≤ k ∧ (φ^[k]) H₁ = H₁ := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hlt
      · refine ⟨b.1 - a.1, by omega, (φ.injective.iterate a.1) ?_⟩
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le hlt.le]; exact heq.symm
      · refine ⟨a.1 - b.1, by omega, (φ.injective.iterate b.1) ?_⟩
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le hlt.le]; exact heq
    obtain ⟨k, hk1, hk_eq⟩ := hex_k
    have hH₁_le : H₁ ≤ φ H₁ := by
      calc H₁ = (φ^[k]) H₁ := hk_eq.symm
        _ = (φ^[k - 1 + 1]) H₁ := by rw [show k - 1 + 1 = k by omega]
        _ = φ ((φ^[k - 1]) H₁) := Function.iterate_succ_apply' φ (k - 1) H₁
        _ ≤ φ H₁ := φ.monotone (hmono (k - 1))
    have hφ_eq : f₂ (f₁ H₁) = H₁ := le_antisymm hφ hH₁_le
    exact ⟨f₁, f₂.injective (le_antisymm (f₂.monotone hf₁) (hf₂.trans hφ_eq.symm.le))⟩

/-- Unfolding of `≤` on `AutCl' G` on class representatives. -/
@[simp, grind =]
theorem AutCl'.mk_le_mk_iff [Finite G] {H K : Subgroup G} :
    AutCl'.mk H ≤ AutCl'.mk K ↔ ∃ f : Subgroup G ≃o Subgroup G, f H ≤ K := Iff.rfl

/-- The bottom element `[⊥]'` of `AutCl' G` for finite $G$. -/
instance AutCl'.instOrderBot [Finite G] : OrderBot (AutCl' G) where
  bot := AutCl'.mk ⊥
  bot_le x := Quotient.inductionOn x fun _ ↦ ⟨OrderIso.refl _, bot_le⟩

/-- The top element `[⊤]'` of `AutCl' G` for finite $G$. -/
instance AutCl'.instOrderTop [Finite G] : OrderTop (AutCl' G) where
  top := AutCl'.mk ⊤
  le_top x := Quotient.inductionOn x fun _ ↦ ⟨OrderIso.refl _, le_top⟩

/-- Bounded order instance on `AutCl' G` for finite $G$. -/
instance AutCl'.instBoundedOrder [Finite G] : BoundedOrder (AutCl' G) where

/-- `AutCl' G` is finite whenever `G` is finite. -/
noncomputable instance AutCl'.instFintype [Fintype G] : Fintype (AutCl' G) := by
  classical
  exact Quotient.fintype (projSetoid G)

end AutClPrimeOps

/-- Canonical order-preserving map $\mathrm{AutCl}(G) \to_o \mathrm{AutCl}'(G)$ sending $[H]$ to
$[H]'$. -/
def AutCl.toAutCl' (G : Type*) [Group G] [Finite G] : AutCl G →o AutCl' G where
  toFun := Quotient.map id fun _ _ ⟨f, hf⟩ ↦ ⟨f.mapSubgroup, hf⟩
  monotone' x y := Quotient.inductionOn₂ x y fun _ _ ⟨f, hf⟩ ↦ ⟨f.mapSubgroup, hf⟩

/-! ### 3. Unconditional Non-Degenerate Witnesses for Section 4 -/

private noncomputable def subgroupPrimeOrderIsoBool (p : ℕ) [Fact p.Prime] :
    Subgroup (Multiplicative (ZMod p)) ≃o Bool := by
  classical
  have hp : p.Prime := Fact.out
  have hbot_top : ∀ H : Subgroup (Multiplicative (ZMod p)), H = ⊥ ∨ H = ⊤ := fun H ↦ by
    have hdvd : Nat.card ↥H ∣ p := by
      have h := Subgroup.card_subgroup_dvd_card H
      rwa [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at h
    rcases (Nat.dvd_prime hp).mp hdvd with h1 | hp'
    · exact Or.inl (Subgroup.card_eq_one.mp h1)
    · exact Or.inr (Subgroup.eq_top_of_card_eq H (by
        rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, hp']))
  refine
    { toFun := fun H ↦ decide (H ≠ ⊥)
      invFun := fun b ↦ if b then ⊤ else ⊥
      left_inv := fun H ↦ ?_
      right_inv := fun b ↦ ?_
      map_rel_iff' := fun {H K} ↦ ?_ }
  · rcases hbot_top H with rfl | rfl <;> simp
  · cases b <;> simp [bot_ne_top.symm]
  · rcases hbot_top H with rfl | rfl <;> rcases hbot_top K with rfl | rfl <;> simp

/-- Unconditional non-degenerate witnesses for Section 4:
1. `HeisFig9Poset` has cardinality $5$ and is not totally ordered;
2. $\mathbb{Z}_2$ and $\mathbb{Z}_3$ are non-isomorphic yet have order-isomorphic $\mathrm{AutCl}$
   (Problem 2);
3. on $\mathbb{Z}_6$, the subgroups of order $2$ and $3$ satisfy $\neg \mathrm{AutRel}(H_2, H_3)$
   yet $\mathrm{ProjRel}(H_2, H_3)$ and $[H_2]' = [H_3]'$ in $\mathrm{AutCl}'(\mathbb{Z}_6)$
   (Problem 3). -/
theorem witness_heisFig9Poset_and_autClPrime :
    Nat.card HeisFig9Poset = 5 ∧
    ¬ Std.Total (· ≤ · : HeisFig9Poset → HeisFig9Poset → Prop) ∧
    (¬ Nonempty (Multiplicative (ZMod 2) ≃* Multiplicative (ZMod 3)) ∧
      Nonempty (AutCl (Multiplicative (ZMod 2)) ≃o AutCl (Multiplicative (ZMod 3)))) ∧
    (let H₂ : Subgroup (Multiplicative (ZMod 6)) := Subgroup.zpowers (Multiplicative.ofAdd 3)
     let H₃ : Subgroup (Multiplicative (ZMod 6)) := Subgroup.zpowers (Multiplicative.ofAdd 2)
     Nat.card ↥H₂ = 2 ∧ Nat.card ↥H₃ = 3 ∧
     ¬ AutRel H₂ H₃ ∧ ProjRel H₂ H₃ ∧ AutCl'.mk H₂ = AutCl'.mk H₃) := by
  classical
  refine ⟨HeisFig9Poset.natCard_eq, HeisFig9Poset.not_total_le, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨e⟩
    have hc := Nat.card_congr e.toEquiv
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at hc
    omega
  · exact ⟨((AutCl.zmodOrderIso 2).symm.trans (subgroupPrimeOrderIsoBool 2)).trans
      ((subgroupPrimeOrderIsoBool 3).symm.trans (AutCl.zmodOrderIso 3))⟩
  · let G := Multiplicative (ZMod 6)
    let H₂ : Subgroup G := Subgroup.zpowers (Multiplicative.ofAdd 3)
    let H₃ : Subgroup G := Subgroup.zpowers (Multiplicative.ofAdd 2)
    have hcardG : Nat.card G = 6 := by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    have hH₂ : Nat.card ↥H₂ = 2 := by
      rw [Nat.card_zpowers, orderOf_eq_iff (by decide)]
      refine ⟨by decide, fun m hm _ ↦ ?_⟩; interval_cases m; decide
    have hH₃ : Nat.card ↥H₃ = 3 := by
      rw [Nat.card_zpowers, orderOf_eq_iff (by decide)]
      refine ⟨by decide, fun m hm _ ↦ ?_⟩; interval_cases m <;> decide
    have hnaut : ¬ AutRel H₂ H₃ := by
      rintro ⟨f, hf⟩
      have hc := (Nat.card_congr (f.subgroupMap H₂).toEquiv.symm).trans hH₂
      change Nat.card ↥(H₂.map f.toMonoidHom) = 2 at hc; rw [hf, hH₃] at hc; omega
    have hcases : ∀ H : Subgroup G, H = ⊥ ∨ H = H₂ ∨ H = H₃ ∨ H = ⊤ := fun H ↦ by
      have hdvd : Nat.card ↥H ∣ 6 := by
        have h := Subgroup.card_subgroup_dvd_card H
        rwa [hcardG] at h
      have hpos : 0 < Nat.card ↥H := Nat.card_pos
      have hle : Nat.card ↥H ≤ 6 := Nat.le_of_dvd (by decide) hdvd
      have hc : Nat.card ↥H = 1 ∨ Nat.card ↥H = 2 ∨ Nat.card ↥H = 3 ∨ Nat.card ↥H = 6 := by
        interval_cases h : Nat.card ↥H <;> simp_all
      rcases hc with hc | hc | hc | hc
      · exact Or.inl (Subgroup.card_eq_one.mp hc)
      · exact Or.inr (Or.inl (IsCyclic.subgroup_eq_iff_card_eq.mpr (hc.trans hH₂.symm)))
      · exact Or.inr (Or.inr (Or.inl (IsCyclic.subgroup_eq_iff_card_eq.mpr (hc.trans hH₃.symm))))
      · exact Or.inr (Or.inr (Or.inr (Subgroup.eq_top_of_card_eq H (hc.trans hcardG.symm))))
    have hnot23 : ¬ H₂ ≤ H₃ := fun hle ↦ by
      have := Subgroup.card_dvd_of_le hle; rw [hH₂, hH₃] at this; omega
    have hnot32 : ¬ H₃ ≤ H₂ := fun hle ↦ by
      have := Subgroup.card_dvd_of_le hle; rw [hH₂, hH₃] at this; omega
    have hne23 : H₂ ≠ H₃ := fun h ↦ hnot23 h.le
    have hne2bot : H₂ ≠ ⊥ := fun h ↦ by rw [h, Subgroup.card_bot] at hH₂; omega
    have hne3bot : H₃ ≠ ⊥ := fun h ↦ by rw [h, Subgroup.card_bot] at hH₃; omega
    have hne2top : H₂ ≠ ⊤ := fun h ↦ by rw [h, Subgroup.card_top, hcardG] at hH₂; omega
    have hne3top : H₃ ≠ ⊤ := fun h ↦ by rw [h, Subgroup.card_top, hcardG] at hH₃; omega
    let swap : Subgroup G → Subgroup G :=
      fun H ↦ if H = H₂ then H₃ else if H = H₃ then H₂ else H
    have hswap_bot : swap ⊥ = ⊥ := by simp [swap, hne2bot.symm, hne3bot.symm]
    have hswap_H₂ : swap H₂ = H₃ := by simp [swap]
    have hswap_H₃ : swap H₃ = H₂ := by simp [swap, hne23.symm]
    have hswap_top : swap ⊤ = ⊤ := by simp [swap, hne2top.symm, hne3top.symm]
    have hswap_inv : Function.Involutive swap := fun H ↦ by
      rcases hcases H with rfl | rfl | rfl | rfl
      · simp [hswap_bot]
      · simp [hswap_H₂, hswap_H₃]
      · simp [hswap_H₂, hswap_H₃]
      · simp [hswap_top]
    let f : Subgroup G ≃o Subgroup G :=
      { toFun := swap
        invFun := swap
        left_inv := hswap_inv
        right_inv := hswap_inv
        map_rel_iff' := fun {A B} ↦ by
          change swap A ≤ swap B ↔ A ≤ B
          rcases hcases A with rfl | rfl | rfl | rfl <;> rcases hcases B with rfl | rfl | rfl | rfl
          all_goals simp only [hswap_bot, hswap_H₂, hswap_H₃, hswap_top]
          all_goals simp [hnot23, hnot32, hne2bot, hne3bot, top_le_iff, hne2top, hne3top] }
    have hproj : ProjRel H₂ H₃ := ⟨f, hswap_H₂⟩
    exact ⟨hH₂, hH₃, hnaut, hproj, AutCl'.mk_eq_mk_iff.mpr hproj⟩

end Papers.arxiv_2511_00433
