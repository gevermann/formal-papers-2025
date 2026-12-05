module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédéric Fauvet, Frédéric Menous, David
   Sauzin, "Explicit linearization of multi-dimensional germs and vector fields through Ecalle's
   tree expansions", arXiv:2507.13216 (v2), https://arxiv.org/abs/2507.13216v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_13216.FormalOperators
import all Papers.arxiv_2507_13216.Defs
import all Papers.arxiv_2507_13216.TreeDefs
import Mathlib.Data.Multiset.Powerset

/-!
# Coseparativity of Ecalle's Coarmould

This module formalizes the coseparativity coproduct law for Ecalle's coarmould $D_\bullet(a)$
(`propcosepcontractsepnu`, `eqcoloiDF`) from §3.3 of Fauvet–Menous–Sauzin (`arXiv:2507.13216v2`).

## Main declarations

- `forestSplits`: finite set of ordered pairs `(F₁, F₂)` with `F₁ * F₂ = F`.
- `mem_forestSplits_iff`: membership characterization in `forestSplits F`.
- `coarmould_mul`: coseparativity identity
  `coarmould a F (φ * ψ) = ∑ p ∈ forestSplits F, coarmould a p.1 φ * coarmould a p.2 ψ`.

## Source correspondence

Compiled source: `FMS_ArbolinMulti_2026_08_04.tex`.

- §3.3: `forestSplits`,
  `mem_forestSplits_iff`, `coarmould_mul`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2507_13216

public section

private lemma pderiv_comm_series {ν : ℕ} (i j : Fin ν) (φ : FormalSeries ν) :
    MvPowerSeries.pderiv i (MvPowerSeries.pderiv j φ) =
      MvPowerSeries.pderiv j (MvPowerSeries.pderiv i φ) := by
  refine MvPowerSeries.ext fun d ↦ ?_
  simp only [MvPowerSeries.coeff_pderiv]
  by_cases hij : i = j
  · subst hij; rfl
  · have hadd : d + Finsupp.single i (1 : ℕ) + Finsupp.single j (1 : ℕ) =
        d + Finsupp.single j (1 : ℕ) + Finsupp.single i (1 : ℕ) := by ac_rfl
    have hdi : (d + Finsupp.single j (1 : ℕ)) i = d i := by
      rw [Finsupp.add_apply, Finsupp.single_apply,
        ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hij), add_zero]
    have hdj : (d + Finsupp.single i (1 : ℕ)) j = d j := by
      rw [Finsupp.add_apply, Finsupp.single_apply,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hij), add_zero]
    rw [hadd, hdi, hdj]
    ring

/-- Finite set of all ordered forest pairs `(F₁, F₂)` whose product equals `F`. -/
noncomputable def forestSplits {ν : ℕ} (F : NForest ν) : Finset (NForest ν × NForest ν) :=
  by classical exact F.trees.powerset.toFinset.image fun m ↦ (⟨m⟩, ⟨F.trees - m⟩)

theorem mem_forestSplits_iff {ν : ℕ} {F : NForest ν} {p : NForest ν × NForest ν} :
    p ∈ forestSplits F ↔ p.1 * p.2 = F := by
  classical
  simp only [forestSplits, Finset.mem_image, Multiset.mem_toFinset, Multiset.mem_powerset]
  constructor
  · rintro ⟨m, hm, rfl⟩
    ext1
    exact add_tsub_cancel_of_le hm
  · intro hp
    refine ⟨p.1.trees, ?_, ?_⟩
    · rw [← hp, NForest.trees_mul]
      exact le_self_add
    · ext1
      · rfl
      · dsimp only
        rw [← hp, NForest.trees_mul, add_tsub_cancel_left]

private def listSplits {α : Type*} : List α → List (List α × List α)
  | [] => [([], [])]
  | x :: xs =>
    (listSplits xs).map (fun p ↦ (x :: p.1, p.2)) ++
      (listSplits xs).map (fun p ↦ (p.1, x :: p.2))

private lemma list_mul_sum {α : Type*} [Semiring α] (c : α) (l : List α) :
    c * l.sum = (l.map (c * ·)).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp [mul_add, ih]

private lemma orderedForestOp_swap {ν : ℕ}
    (op : NTree ν → FormalSeries ν → FormalSeries ν) (U V : NTree ν) (rest : List (NTree ν)) :
    NForest.orderedForestOp op (U :: V :: rest) =
      NForest.orderedForestOp op (V :: U :: rest) := by
  ext1 φ
  simp only [NForest.orderedForestOp_cons, LinearMap.sum_apply, LinearMap.comp_apply,
    Algebra.lsmul_apply, smul_eq_mul, Derivation.coeFn_coe, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pderiv_comm_series]
  ring

private lemma orderedForestOp_perm {ν : ℕ}
    (op : NTree ν → FormalSeries ν → FormalSeries ν) {l₁ l₂ : List (NTree ν)} (h : l₁.Perm l₂) :
    NForest.orderedForestOp op l₁ = NForest.orderedForestOp op l₂ := by
  induction h with
  | nil => rfl
  | cons U _ ih => simp only [NForest.orderedForestOp_cons, ih]
  | swap U V rest => exact orderedForestOp_swap op V U rest
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma orderedForestOp_sortedTrees {ν : ℕ} (a : NonlinPart ν) (l : List (NTree ν))
    (φ : FormalSeries ν) :
    NForest.orderedForestOp (fun T ψ ↦ NForest.coarmouldTree a T ψ) l φ =
      ((⟨Multiset.ofList l⟩ : NForest ν).multFactor : ℂ) •
        NForest.coarmould a ⟨Multiset.ofList l⟩ φ := by
  let F : NForest ν := ⟨Multiset.ofList l⟩
  have hperm : l.Perm F.sortedTrees := by
    rw [← Multiset.coe_eq_coe, F.multiset_sortedTrees]
  rw [orderedForestOp_perm _ hperm, NForest.coarmould_def, LinearMap.smul_apply,
    smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt F.multFactor_pos)),
    one_smul]

private lemma orderedForestOp_mul {ν : ℕ}
    (op : NTree ν → FormalSeries ν → FormalSeries ν) (l : List (NTree ν))
    (φ ψ : FormalSeries ν) :
    NForest.orderedForestOp op l (φ * ψ) =
      ((listSplits l).map fun p ↦
        NForest.orderedForestOp op p.1 φ * NForest.orderedForestOp op p.2 ψ).sum := by
  induction l generalizing φ ψ with
  | nil => simp [listSplits, NForest.orderedForestOp_nil]
  | cons U rest ih =>
    simp only [listSplits, List.map_append, List.sum_append, List.map_map, Function.comp_def]
    rw [NForest.orderedForestOp_cons, LinearMap.sum_apply]
    have hstep : ∀ i : Fin ν,
        ((Algebra.lsmul ℂ ℂ (FormalSeries ν) (op U (MvPowerSeries.X i))) ∘ₗ
          (NForest.orderedForestOp op rest ∘ₗ (MvPowerSeries.pderiv i).toLinearMap)) (φ * ψ) =
          op U (MvPowerSeries.X i) *
            ((listSplits rest).map fun p ↦
              NForest.orderedForestOp op p.1 (MvPowerSeries.pderiv i φ) *
                NForest.orderedForestOp op p.2 ψ).sum +
          op U (MvPowerSeries.X i) *
            ((listSplits rest).map fun p ↦
              NForest.orderedForestOp op p.1 φ *
                NForest.orderedForestOp op p.2 (MvPowerSeries.pderiv i ψ)).sum := by
      intro i
      simp only [LinearMap.comp_apply, Algebra.lsmul_apply, smul_eq_mul, Derivation.coeFn_coe]
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm ψ, add_comm, map_add,
        ih, ih, mul_add]
    simp_rw [hstep, Finset.sum_add_distrib]
    have hsumL : ∀ (L : List (List (NTree ν) × List (NTree ν)))
        (g : List (NTree ν) × List (NTree ν) → Fin ν → FormalSeries ν),
        (∑ i : Fin ν, (L.map fun p ↦ g p i).sum) =
          (L.map fun p ↦ ∑ i : Fin ν, g p i).sum := by
      intro L g
      induction L with
      | nil => simp
      | cons a as ihas => simp [Finset.sum_add_distrib, ihas]
    have hlhs : (∑ i : Fin ν, op U (MvPowerSeries.X i) *
        ((listSplits rest).map fun p ↦
          NForest.orderedForestOp op p.1 (MvPowerSeries.pderiv i φ) *
            NForest.orderedForestOp op p.2 ψ).sum) =
        ((listSplits rest).map fun p ↦
          NForest.orderedForestOp op (U :: p.1) φ * NForest.orderedForestOp op p.2 ψ).sum := by
      have h1 : ∀ i : Fin ν,
          op U (MvPowerSeries.X i) * ((listSplits rest).map fun p ↦
            NForest.orderedForestOp op p.1 (MvPowerSeries.pderiv i φ) *
              NForest.orderedForestOp op p.2 ψ).sum =
            ((listSplits rest).map fun p ↦
              (op U (MvPowerSeries.X i) *
                NForest.orderedForestOp op p.1 (MvPowerSeries.pderiv i φ)) *
                  NForest.orderedForestOp op p.2 ψ).sum := by
        intro i
        rw [list_mul_sum, List.map_map]
        refine congrArg List.sum (List.map_congr_left fun p _ ↦ ?_)
        simp only [Function.comp_def]
        ring
      simp_rw [h1, hsumL]
      refine congrArg List.sum (List.map_congr_left fun p _ ↦ ?_)
      rw [NForest.orderedForestOp_cons, LinearMap.sum_apply, ← Finset.sum_mul]
      rfl
    have hrhs : (∑ i : Fin ν, op U (MvPowerSeries.X i) *
        ((listSplits rest).map fun p ↦
          NForest.orderedForestOp op p.1 φ *
            NForest.orderedForestOp op p.2 (MvPowerSeries.pderiv i ψ)).sum) =
        ((listSplits rest).map fun p ↦
          NForest.orderedForestOp op p.1 φ * NForest.orderedForestOp op (U :: p.2) ψ).sum := by
      have h1 : ∀ i : Fin ν,
          op U (MvPowerSeries.X i) * ((listSplits rest).map fun p ↦
            NForest.orderedForestOp op p.1 φ *
              NForest.orderedForestOp op p.2 (MvPowerSeries.pderiv i ψ)).sum =
            ((listSplits rest).map fun p ↦
              NForest.orderedForestOp op p.1 φ *
                (op U (MvPowerSeries.X i) *
                  NForest.orderedForestOp op p.2 (MvPowerSeries.pderiv i ψ))).sum := by
        intro i
        rw [list_mul_sum, List.map_map]
        refine congrArg List.sum (List.map_congr_left fun p _ ↦ ?_)
        simp only [Function.comp_def]
        ring
      simp_rw [h1, hsumL]
      refine congrArg List.sum (List.map_congr_left fun p _ ↦ ?_)
      rw [NForest.orderedForestOp_cons, LinearMap.sum_apply, ← Finset.mul_sum]
      rfl
    rw [hlhs, hrhs]

private lemma multFactor_eq {ν : ℕ} (F : NForest ν) :
    F.multFactor = ∏ T ∈ F.trees.toFinset, (F.trees.count T).factorial := rfl

private lemma multFactor_cons {ν : ℕ} (T : NTree ν) (m : Multiset (NTree ν)) :
    (⟨T ::ₘ m⟩ : NForest ν).multFactor = (m.count T + 1) * (⟨m⟩ : NForest ν).multFactor := by
  classical
  rw [multFactor_eq, multFactor_eq]
  dsimp only
  by_cases hT : T ∈ m
  · have hfs : (T ::ₘ m).toFinset = m.toFinset := by
      ext x; simp [hT]
    rw [hfs, ← Finset.mul_prod_erase _ _ (Multiset.mem_toFinset.mpr hT),
      ← Finset.mul_prod_erase m.toFinset _ (Multiset.mem_toFinset.mpr hT)]
    rw [Multiset.count_cons_self, Nat.factorial_succ, mul_assoc]
    congr 2
    refine Finset.prod_congr rfl fun x hx ↦ ?_
    rw [Multiset.count_cons_of_ne (Finset.mem_erase.mp hx).1]
  · have hfs : (T ::ₘ m).toFinset = insert T m.toFinset := by ext x; simp
    have hnot : T ∉ m.toFinset := by simp [hT]
    rw [hfs, Finset.prod_insert hnot, Multiset.count_cons_self, Multiset.count_eq_zero.mpr hT,
      zero_add, Nat.factorial_one, one_mul, one_mul]
    refine Finset.prod_congr rfl fun x hx ↦ ?_
    have hne : x ≠ T := fun h ↦ hnot (h ▸ hx)
    rw [Multiset.count_cons_of_ne hne]

private lemma forestOfList_splits {ν : ℕ} (l : List (NTree ν)) :
    ∀ p ∈ listSplits l,
      (⟨Multiset.ofList p.1⟩ : NForest ν) * ⟨Multiset.ofList p.2⟩ = ⟨Multiset.ofList l⟩ := by
  induction l with
  | nil =>
    intro p hp
    simp only [listSplits, List.mem_singleton] at hp
    subst hp
    ext1; simp
  | cons U rest ih =>
    intro p hp
    simp only [listSplits, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · have hsub : Multiset.ofList q.1 + Multiset.ofList q.2 = Multiset.ofList rest :=
        congrArg NForest.trees (ih q hq)
      ext1
      dsimp only
      rw [NForest.trees_mul, ← Multiset.cons_coe, Multiset.cons_add, hsub, Multiset.cons_coe]
    · have hsub : Multiset.ofList q.1 + Multiset.ofList q.2 = Multiset.ofList rest :=
        congrArg NForest.trees (ih q hq)
      ext1
      dsimp only
      rw [NForest.trees_mul, ← Multiset.cons_coe, Multiset.add_cons, hsub, Multiset.cons_coe]

private lemma countP_listSplits_mul_multFactor {ν : ℕ} :
    ∀ (l : List (NTree ν)) (F₁ : NForest ν), F₁.trees ≤ Multiset.ofList l →
      (listSplits l).countP (fun p ↦ decide ((⟨Multiset.ofList p.1⟩ : NForest ν) = F₁)) *
          F₁.multFactor * (⟨Multiset.ofList l - F₁.trees⟩ : NForest ν).multFactor =
        (⟨Multiset.ofList l⟩ : NForest ν).multFactor := by
  intro l
  induction l with
  | nil =>
    intro F₁ hle
    simp only [Multiset.coe_nil, Multiset.le_zero] at hle
    have hF₁ : F₁ = 1 := by ext1; exact hle
    subst hF₁
    have hnil : (⟨Multiset.ofList ([] : List (NTree ν))⟩ : NForest ν) = 1 := by ext1; simp
    have hmf1 : (1 : NForest ν).multFactor = 1 := by simp [multFactor_eq]
    have hsub : (⟨Multiset.ofList ([] : List (NTree ν)) - NForest.trees (1 : NForest ν)⟩ :
        NForest ν) = 1 := by ext1; simp
    have hcnt : List.countP (fun p : List (NTree ν) × List (NTree ν) ↦
        decide ((⟨Multiset.ofList p.1⟩ : NForest ν) = 1)) [([], [])] = 1 := by
      rw [List.countP_cons, decide_eq_true hnil, List.countP_nil]; simp
    rw [listSplits, hcnt, hnil, hsub, hmf1, one_mul, one_mul]
  | cons T rest ih =>
    intro F₁ hle
    have hcons :
        (listSplits (T :: rest)).countP
            (fun p ↦ decide ((⟨Multiset.ofList p.1⟩ : NForest ν) = F₁)) =
          (listSplits rest).countP
              (fun p ↦ decide ((⟨T ::ₘ Multiset.ofList p.1⟩ : NForest ν) = F₁)) +
            (listSplits rest).countP
              (fun p ↦ decide ((⟨Multiset.ofList p.1⟩ : NForest ν) = F₁)) := by
      simp only [listSplits, List.countP_append, List.countP_map]
      rfl
    have hTrest : (⟨Multiset.ofList (T :: rest)⟩ : NForest ν) = ⟨T ::ₘ Multiset.ofList rest⟩ :=
      rfl
    rw [hcons, hTrest, multFactor_cons T (Multiset.ofList rest)]
    by_cases hT : T ∈ F₁.trees
    · let F₁' : NForest ν := ⟨F₁.trees.erase T⟩
      have hF₁_eq : F₁.trees = T ::ₘ F₁'.trees := (Multiset.cons_erase hT).symm
      have hF₁_m : F₁ = ⟨T ::ₘ F₁'.trees⟩ := by ext1; exact hF₁_eq
      have hmult₁ : F₁.multFactor = (F₁'.trees.count T + 1) * F₁'.multFactor := by
        conv_lhs => rw [hF₁_m]
        exact multFactor_cons T F₁'.trees
      have hle' : F₁'.trees ≤ Multiset.ofList rest := by
        rw [Multiset.le_iff_count] at hle ⊢
        intro x
        have hx := hle x
        rw [← Multiset.cons_coe, hF₁_eq] at hx
        by_cases hxT : x = T
        · subst hxT; simp only [Multiset.count_cons_self] at hx ⊢; omega
        · simp only [Multiset.count_cons_of_ne hxT] at hx ⊢; exact hx
      have hfirst :
          (listSplits rest).countP
              (fun p ↦ decide ((⟨T ::ₘ Multiset.ofList p.1⟩ : NForest ν) = F₁)) =
            (listSplits rest).countP
              (fun p ↦ decide ((⟨Multiset.ofList p.1⟩ : NForest ν) = F₁')) := by
        congr 1; funext p
        simp [NForest.ext_iff, hF₁_eq, -Multiset.cons_coe]
      have hsub1 : Multiset.ofList (T :: rest) - F₁.trees = Multiset.ofList rest - F₁'.trees := by
        rw [← Multiset.cons_coe, hF₁_eq, ← Multiset.singleton_add, ← Multiset.singleton_add,
          add_tsub_add_eq_tsub_left]
      by_cases hle2 : F₁.trees ≤ Multiset.ofList rest
      · have hcount_le : F₁.trees.count T ≤ (Multiset.ofList rest).count T :=
          Multiset.count_le_of_le T hle2
        have hcount1 : F₁.trees.count T = F₁'.trees.count T + 1 := by
          rw [hF₁_eq, Multiset.count_cons_self]
        have hsub2 :
            Multiset.ofList (T :: rest) - F₁.trees =
              T ::ₘ (Multiset.ofList rest - F₁.trees) := by
          rw [← Multiset.cons_coe]
          ext x
          by_cases hxT : x = T
          · subst hxT; simp only [Multiset.count_sub, Multiset.count_cons_self]
            omega
          · simp only [Multiset.count_sub, Multiset.count_cons_of_ne hxT]
        have hmult₂ :
            (⟨Multiset.ofList (T :: rest) - F₁.trees⟩ : NForest ν).multFactor =
              ((Multiset.ofList rest - F₁.trees).count T + 1) *
                (⟨Multiset.ofList rest - F₁.trees⟩ : NForest ν).multFactor := by
          rw [hsub2]
          exact multFactor_cons T (Multiset.ofList rest - F₁.trees)
        have ih₁ := ih F₁' hle'
        have ih₂ := ih F₁ hle2
        rw [← hsub1] at ih₁
        have hsplit1 :
            (listSplits rest).countP
                (fun p ↦ decide ((⟨T ::ₘ Multiset.ofList p.1⟩ : NForest ν) = F₁)) *
              F₁.multFactor *
              (⟨Multiset.ofList (T :: rest) - F₁.trees⟩ : NForest ν).multFactor =
              (F₁'.trees.count T + 1) * (⟨Multiset.ofList rest⟩ : NForest ν).multFactor := by
          rw [hfirst, hmult₁]
          calc
            _ = (F₁'.trees.count T + 1) *
                  ((listSplits rest).countP
                    (fun p ↦ decide ((⟨Multiset.ofList p.1⟩ : NForest ν) = F₁')) *
                    F₁'.multFactor *
                    (⟨Multiset.ofList (T :: rest) - F₁.trees⟩ : NForest ν).multFactor) := by ring
            _ = (F₁'.trees.count T + 1) * (⟨Multiset.ofList rest⟩ : NForest ν).multFactor := by
              rw [ih₁]
        have hsplit2 :
            (listSplits rest).countP
                (fun p ↦ decide ((⟨Multiset.ofList p.1⟩ : NForest ν) = F₁)) *
              F₁.multFactor *
              (⟨Multiset.ofList (T :: rest) - F₁.trees⟩ : NForest ν).multFactor =
              ((Multiset.ofList rest - F₁.trees).count T + 1) *
                (⟨Multiset.ofList rest⟩ : NForest ν).multFactor := by
          rw [hmult₂]
          calc
            _ = ((Multiset.ofList rest - F₁.trees).count T + 1) *
                  ((listSplits rest).countP
                    (fun p ↦ decide ((⟨Multiset.ofList p.1⟩ : NForest ν) = F₁)) *
                    F₁.multFactor *
                    (⟨Multiset.ofList rest - F₁.trees⟩ : NForest ν).multFactor) := by ring
            _ = ((Multiset.ofList rest - F₁.trees).count T + 1) *
                  (⟨Multiset.ofList rest⟩ : NForest ν).multFactor := by rw [ih₂]
        rw [add_mul, add_mul, hsplit1, hsplit2, ← add_mul]
        congr 1
        simp only [Multiset.count_sub]
        omega
      · have hzero :
            (listSplits rest).countP
              (fun p ↦ decide ((⟨Multiset.ofList p.1⟩ : NForest ν) = F₁)) = 0 := by
          rw [List.countP_eq_zero]
          intro p hp hdec
          have heq : (⟨Multiset.ofList p.1⟩ : NForest ν) = F₁ := of_decide_eq_true hdec
          have hsub : Multiset.ofList p.1 ≤ Multiset.ofList rest := by
            have hmul : Multiset.ofList p.1 + Multiset.ofList p.2 = Multiset.ofList rest :=
              congrArg NForest.trees (forestOfList_splits rest p hp)
            rw [← hmul]
            exact le_self_add
          rw [← heq] at hle2
          exact hle2 hsub
        have ih₁ := ih F₁' hle'
        rw [← hsub1] at ih₁
        rw [hzero, add_zero, hfirst, hmult₁]
        have hcnt : F₁'.trees.count T = (Multiset.ofList rest).count T := by
          by_contra hne
          apply hle2
          rw [Multiset.le_iff_count]
          intro x
          have hx := Multiset.count_le_of_le x hle
          rw [← Multiset.cons_coe, hF₁_eq] at hx
          by_cases hxT : x = T
          · subst hxT
            simp only [Multiset.count_cons_self] at hx
            have hle_c := Multiset.count_le_of_le x hle'
            rw [hF₁_eq, Multiset.count_cons_self]
            omega
          · rw [hF₁_eq, Multiset.count_cons_of_ne hxT]
            exact Multiset.count_le_of_le x hle'
        rw [hcnt]
        calc
          _ = ((Multiset.ofList rest).count T + 1) *
                ((listSplits rest).countP
                  (fun p ↦ decide ((⟨Multiset.ofList p.1⟩ : NForest ν) = F₁')) *
                  F₁'.multFactor *
                  (⟨Multiset.ofList (T :: rest) - F₁.trees⟩ : NForest ν).multFactor) := by ring
          _ = ((Multiset.ofList rest).count T + 1) *
                (⟨Multiset.ofList rest⟩ : NForest ν).multFactor := by rw [ih₁]
    · have hzero :
          (listSplits rest).countP
              (fun p ↦ decide ((⟨T ::ₘ Multiset.ofList p.1⟩ : NForest ν) = F₁)) = 0 := by
        rw [List.countP_eq_zero]
        intro p _ hdec
        have heq : T ::ₘ Multiset.ofList p.1 = F₁.trees :=
          congrArg NForest.trees (of_decide_eq_true hdec)
        apply hT
        rw [← heq]
        exact Multiset.mem_cons_self T _
      have hle' : F₁.trees ≤ Multiset.ofList rest := by
        rw [Multiset.le_iff_count] at hle ⊢
        intro x
        have hx := hle x
        rw [← Multiset.cons_coe] at hx
        by_cases hxT : x = T
        · subst hxT; rw [Multiset.count_eq_zero.mpr hT]; exact Nat.zero_le _
        · rw [Multiset.count_cons_of_ne hxT] at hx; exact hx
      have hsub : Multiset.ofList (T :: rest) - F₁.trees =
          T ::ₘ (Multiset.ofList rest - F₁.trees) := by
        rw [← Multiset.cons_coe]
        ext x
        by_cases hxT : x = T
        · subst hxT; simp [Multiset.count_sub, Multiset.count_eq_zero.mpr hT]
        · rw [Multiset.count_cons_of_ne hxT, Multiset.count_sub, Multiset.count_sub,
            Multiset.count_cons_of_ne hxT]
      have hmult₂ :
          (⟨Multiset.ofList (T :: rest) - F₁.trees⟩ : NForest ν).multFactor =
            ((Multiset.ofList rest - F₁.trees).count T + 1) *
              (⟨Multiset.ofList rest - F₁.trees⟩ : NForest ν).multFactor := by
        rw [hsub]
        exact multFactor_cons T (Multiset.ofList rest - F₁.trees)
      have hcnt : (Multiset.ofList rest - F₁.trees).count T = (Multiset.ofList rest).count T := by
        simp [Multiset.count_sub, Multiset.count_eq_zero.mpr hT]
      have ih₂ := ih F₁ hle'
      rw [hzero, zero_add, hmult₂, hcnt]
      calc
        _ = ((Multiset.ofList rest).count T + 1) *
              ((listSplits rest).countP
                (fun p ↦ decide ((⟨Multiset.ofList p.1⟩ : NForest ν) = F₁)) *
                F₁.multFactor *
                (⟨Multiset.ofList rest - F₁.trees⟩ : NForest ν).multFactor) := by ring
        _ = ((Multiset.ofList rest).count T + 1) *
              (⟨Multiset.ofList rest⟩ : NForest ν).multFactor := by rw [ih₂]

private lemma list_countP_congr {α : Type*} (l : List α) {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.countP p = l.countP q := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    rw [List.countP_cons, List.countP_cons, h a List.mem_cons_self,
      ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx)]

private lemma sum_map_fibers {α β M : Type*} [DecidableEq β] [AddCommMonoid M]
    (L : List α) (S : Finset β) (g : α → β) (f : β → M) (hmem : ∀ a ∈ L, g a ∈ S) :
    (L.map (f ∘ g)).sum = ∑ b ∈ S, L.countP (fun a ↦ decide (g a = b)) • f b := by
  induction L with
  | nil => simp
  | cons a as ih =>
    have ha : g a ∈ S := hmem a List.mem_cons_self
    have ih' := ih fun x hx ↦ hmem x (List.mem_cons_of_mem _ hx)
    rw [List.map_cons, List.sum_cons, Function.comp_apply, ih']
    have hcount : ∀ b : β,
        (a :: as).countP (fun x ↦ decide (g x = b)) =
          (if g a = b then 1 else 0) + as.countP (fun x ↦ decide (g x = b)) := by
      intro b
      rw [List.countP_cons]
      by_cases h : g a = b <;> simp [h, add_comm]
    simp_rw [hcount, add_smul, Finset.sum_add_distrib]
    congr 1
    simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, ha, ↓reduceIte]

/-- Coseparativity of `coarmould a F` on products of formal power series
(`propcosepcontractsepnu`, `eqcoloiDF`). -/
theorem coarmould_mul {ν : ℕ} (a : NonlinPart ν) (F : NForest ν) (φ ψ : FormalSeries ν) :
    NForest.coarmould a F (φ * ψ) =
      ∑ p ∈ forestSplits F, NForest.coarmould a p.1 φ * NForest.coarmould a p.2 ψ := by
  classical
  have hsorted : (⟨Multiset.ofList F.sortedTrees⟩ : NForest ν) = F := by
    ext1; exact F.multiset_sortedTrees
  rw [NForest.coarmould_def, LinearMap.smul_apply,
    orderedForestOp_mul _ F.sortedTrees φ ψ]
  let g : List (NTree ν) × List (NTree ν) → NForest ν × NForest ν :=
    fun p ↦ (⟨Multiset.ofList p.1⟩, ⟨Multiset.ofList p.2⟩)
  let f : NForest ν × NForest ν → FormalSeries ν := fun q ↦
    ((q.1.multFactor : ℂ) • NForest.coarmould a q.1 φ) *
      ((q.2.multFactor : ℂ) • NForest.coarmould a q.2 ψ)
  have hmap : ((listSplits F.sortedTrees).map fun p ↦
      NForest.orderedForestOp (fun T χ ↦ NForest.coarmouldTree a T χ) p.1 φ *
        NForest.orderedForestOp (fun T χ ↦ NForest.coarmouldTree a T χ) p.2 ψ) =
      (listSplits F.sortedTrees).map (f ∘ g) := by
    refine List.map_congr_left fun p _ ↦ ?_
    simp only [f, g, Function.comp_def, orderedForestOp_sortedTrees]
  rw [hmap, sum_map_fibers (listSplits F.sortedTrees) (forestSplits F) g f]
  · have hterm : ∀ q ∈ forestSplits F,
        (listSplits F.sortedTrees).countP (fun p ↦ decide (g p = q)) • f q =
          (F.multFactor : ℂ) • (NForest.coarmould a q.1 φ * NForest.coarmould a q.2 ψ) := by
      intro q hq
      have hmul : q.1 * q.2 = F := mem_forestSplits_iff.mp hq
      have hle : q.1.trees ≤ Multiset.ofList F.sortedTrees := by
        rw [F.multiset_sortedTrees, ← hmul, NForest.trees_mul]
        exact le_self_add
      have hq2 : q.2 = ⟨Multiset.ofList F.sortedTrees - q.1.trees⟩ := by
        ext1
        rw [F.multiset_sortedTrees, ← hmul, NForest.trees_mul, add_tsub_cancel_left]
      have hcnt :
          (listSplits F.sortedTrees).countP (fun p ↦ decide (g p = q)) =
            (listSplits F.sortedTrees).countP
              (fun p ↦ decide ((⟨Multiset.ofList p.1⟩ : NForest ν) = q.1)) := by
        refine list_countP_congr (listSplits F.sortedTrees) fun p hp ↦ ?_
        have hfg := forestOfList_splits F.sortedTrees p hp
        rw [hsorted] at hfg
        by_cases hg : g p = q <;>
          by_cases h1 : (⟨Multiset.ofList p.1⟩ : NForest ν) = q.1
        · simp [hg, h1]
        · exact absurd (congrArg Prod.fst hg) h1
        · exfalso; apply hg; refine Prod.ext h1 ?_
          have ha := congrArg NForest.trees hfg
          have hb := congrArg NForest.trees hmul
          rw [NForest.trees_mul, h1] at ha
          rw [NForest.trees_mul] at hb
          ext1; exact add_left_cancel (ha.trans hb.symm)
        · simp [hg, h1]
      have hc :
          (listSplits F.sortedTrees).countP (fun p ↦ decide (g p = q)) *
              q.1.multFactor * q.2.multFactor =
            F.multFactor := by
        rw [hcnt]
        have hfac := countP_listSplits_mul_multFactor F.sortedTrees q.1 hle
        rwa [← hq2, hsorted] at hfac
      have hcC :
          ((listSplits F.sortedTrees).countP (fun p ↦ decide (g p = q)) : ℂ) *
              (q.1.multFactor : ℂ) * (q.2.multFactor : ℂ) =
            (F.multFactor : ℂ) := by exact_mod_cast hc
      simp only [f, ← Nat.cast_smul_eq_nsmul ℂ, smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [mul_comm (q.2.multFactor : ℂ) _, ← mul_assoc, hcC]
    rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt F.multFactor_pos)), one_smul]
  · intro p hp
    rw [mem_forestSplits_iff]
    have h1 := forestOfList_splits F.sortedTrees p hp
    rwa [hsorted] at h1

end

end Papers.arxiv_2507_13216
