module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward E. Allen, Kyle Celano, Sarah K.
   Mason, "A new proof of an Eğecioğlu--Remmel inverse Kostka matrix problem via a
   Garsia--Milne involution involving Sym and NSym", arXiv:2511.18156v1,
   https://arxiv.org/abs/2511.18156v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_18156.KostkaNSym
public import TauCeti.Combinatorics.Young.BenderKnuth
import PaperLib.Combinatorics.Enumerative.GarsiaMilne
import Mathlib.Tactic.FinCases

/-!
# Classical Inverse Kostka Matrix Identity ($K K^{-1} = I$) via Tunnel Hook Coverings

Formalizes the symmetric-function half of Section 3 (`section:k-k-inv`) and the combinatorial
Eğecioğlu--Remmel theorem of `arXiv:2511.18156v1` under standard Lean axioms.

## Formalization Notes
- `alg:KKinverseSym-row-labeling` Steps (1)--(2): literal text sets sentinel $m = \ell(\lambda)$
  when no row satisfies $q_i \neq i$ and fixes $(S, T)$ when $m = \ell(\lambda)$, failing when
  $\ell(\lambda) < \ell(\mu)$ and row $\ell(\lambda)$ violates (e.g. $n = 2$, $\lambda = (2)$,
  $\mu = (1, 1)$, $S = [[2, 2]]$, $\sigma = [2, 1]$, proved in `chiLiteral_erratum_example`).
  The repaired definition branches directly on `∃ i, rowMaxSym S i ≠ i`.
-/

public section
namespace Papers.arxiv_2511_18156
open Finset SemistandardYoungTableau YoungDiagram TauCeti TunnelHookCovering

/-- Carrier type of bounded SSYT and tunnel hook covering pairs for `(λ, μ)`. -/
abbrev PairCarrierSym {n : ℕ} (lam mu : n.Partition) :=
  BoundedSSYT (partitionToComp mu).length (ofPartition lam) × THC (partitionToComp mu)

/-! ### Permuted $\Delta$-Content, Pair Set $B_{\lambda,\mu}$, and Signed Sum Factorization -/
section PairSetSym
/-- Permuted $\Delta$-sequence $\Delta_{\sigma^{-1}}(T)_i = \Delta_{\sigma^{-1}(i)}(T)$. -/
def deltaInvContent {μ : List ℕ+} (T : THC μ) (i : Fin μ.length) : ℤ := T.delta (T.perm.symm i)
theorem deltaInvContent_def {μ : List ℕ+} (T : THC μ) :
    deltaInvContent T = fun i ↦ T.delta (T.perm.symm i) := by rfl
@[simp] theorem deltaInvContent_apply {μ : List ℕ+} (T : THC μ) (i : Fin μ.length) :
    deltaInvContent T i = T.delta (T.perm.symm i) := by rfl
theorem deltaInvContent_eq {μ : List ℕ+} (T : THC μ) (i : Fin μ.length) :
    deltaInvContent T i = (μ[T.perm.symm i].val : ℤ) + (i : ℕ) - (T.perm.symm i : ℕ) := by
  rw [deltaInvContent_apply, T.delta_eq, Equiv.apply_symm_apply]
theorem nonneg_deltaInvContent_iff {μ : List ℕ+} (T : THC μ) :
    (∀ i : Fin μ.length, 0 ≤ deltaInvContent T i) ↔ ∀ i : Fin μ.length, 0 ≤ T.delta i :=
  ⟨fun h i ↦ by simpa using h (T.perm i), fun h i ↦ h (T.perm.symm i)⟩
/-- Signed pair set $B_{\lambda,\mu}$ with `0 ≤ Δ(T)` and `content(S) = deltaInvContent T`. -/
noncomputable def pairSetKKInvSym {n : ℕ} (lam mu : n.Partition) :
    Finset (PairCarrierSym lam mu) := by classical exact univ.filter fun p ↦
  (∀ i, 0 ≤ p.2.delta i) ∧ ∀ i, (p.1.1.content i.1 : ℤ) = deltaInvContent p.2 i
@[simp] theorem mem_pairSetKKInvSym {n : ℕ} {lam mu : n.Partition} {p : PairCarrierSym lam mu} :
    p ∈ pairSetKKInvSym lam mu ↔ (∀ i, 0 ≤ p.2.delta i) ∧ ∀ i : Fin (partitionToComp mu).length,
      (p.1.1.content i.1 : ℤ) = deltaInvContent p.2 i := by classical simp [pairSetKKInvSym]
theorem mem_pairSetKKInvSym_iff_content {n : ℕ} {lam mu : n.Partition}
    {p : PairCarrierSym lam mu} : p ∈ pairSetKKInvSym lam mu ↔
      ∀ i : Fin (partitionToComp mu).length, (p.1.1.content i.1 : ℤ) = deltaInvContent p.2 i :=
  ⟨fun h ↦ (mem_pairSetKKInvSym.mp h).2, fun h ↦ mem_pairSetKKInvSym.mpr
    ⟨(nonneg_deltaInvContent_iff p.2).mp fun i ↦ h i ▸ Int.natCast_nonneg _, h⟩⟩
theorem length_partitionToComp_le_of_pairCarrierSym {n : ℕ} {lam mu : n.Partition}
    (p : PairCarrierSym lam mu) :
    (partitionToComp lam).length ≤ (partitionToComp mu).length := by
  rw [length_partitionToComp, ← colLen_zero_ofPartition]
  exact not_lt.mp fun hlt ↦ (BoundedSSYT.isEmpty_of_lt_colLen hlt).false p.1
/-- Canonical equivalence between `pairSetKKInvSym lam mu` and unrestricted `(S, T)` pairs
whose full content on `ℕ` equals `deltaInvContent T` extended by zero. -/
def pairSetKKInvSymEquivUnbounded {n : ℕ} (lam mu : n.Partition) :
    {p // p ∈ pairSetKKInvSym lam mu} ≃
      {p : SemistandardYoungTableau (ofPartition lam) × THC (partitionToComp mu) //
        ∀ k, (p.1.content k : ℤ) = if hk : k < (partitionToComp mu).length then
          deltaInvContent p.2 ⟨k, hk⟩ else 0} where
  toFun p := ⟨(p.1.1.1, p.1.2), fun k ↦ if hk : k < (partitionToComp mu).length then
      (dite_eq_left hk).symm ▸ (mem_pairSetKKInvSym.mp p.2).2 ⟨k, hk⟩
    else by rw [dite_eq_right hk, BoundedSSYT.content_eq_zero p.1.1 (by omega)]; rfl⟩
  invFun p := ⟨(⟨p.1.1, fun r c hrc ↦ by_contra fun hge ↦ by
      have hpos : 0 < p.1.1.content (p.1.1 r c) := content_apply _ _ ▸ card_pos.mpr
        ⟨(r, c), mem_filter.mpr ⟨(mem_cells _).mpr hrc, rfl⟩⟩
      have h0 := p.2 (p.1.1 r c); rw [dite_eq_right hge] at h0; omega⟩, p.1.2),
    mem_pairSetKKInvSym_iff_content.mpr fun i ↦ (dite_eq_left i.2) ▸ p.2 i.1⟩
  left_inv _ := Subtype.ext (Prod.ext (Subtype.ext rfl) rfl); right_inv _ := Subtype.ext rfl
private lemma card_fiber_eq_kostka_exists {n : ℕ} (lam mu : n.Partition)
    {T : THC (partitionToComp mu)} (hpos : ∀ i, 0 ≤ T.delta i) :
    ∃ gamma : n.Partition, gamma.parts = ↑(T.content.map PNat.val) ∧
      ((pairSetKKInvSym lam mu).filter fun p ↦ p.2 = T).card = kostkaNumber lam gamma := by
  classical let ℓ := (partitionToComp mu).length
  let d : Fin ℓ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ (deltaInvContent T i).toNat
  have hc (i : Fin ℓ) : ((d i : ℕ) : ℤ) = deltaInvContent T i := Int.toNat_of_nonneg (hpos _)
  have hs := congrArg (Nat.cast (R := ℤ)) (compWeight_eq_of_mem_thcSet
    ((mem_thcSet_iff T.content _ T).mpr ⟨hpos, rfl⟩))
  rw [compWeight_partitionToComp, T.content_def, NSym.compWeight_flattenIntSeq hpos] at hs
  have hsum : (∑ i, (d i : ℤ)) = ∑ i, deltaInvContent T i := sum_congr rfl fun i _ ↦ hc i
  rw [show (∑ i, deltaInvContent T i) = ∑ i, T.delta i from
    Equiv.sum_comp T.perm.symm T.delta, hs] at hsum
  have hd : d.degree = n := Int.natCast_inj.mp (by simpa [Finsupp.degree_eq_sum] using hsum)
  let g : Fin ℓ ≃ Fin ℓ :=
    (finCongr (Fintype.card_fin ℓ).symm).trans (Fintype.equivFin (Fin ℓ)).symm
  let d2 : Fin ℓ →₀ ℕ := d.mapDomain g
  have hd2 : d2.degree = n := by
    rw [Finsupp.degree_eq_sum]; simp only [d2, ← Finsupp.equivMapDomain_eq_mapDomain]
    rw [sum_congr rfl fun i _ ↦ Finsupp.equivMapDomain_apply g d i, Equiv.sum_comp g.symm]
    exact Finsupp.degree_eq_sum d ▸ hd
  have hcard1 : ((pairSetKKInvSym lam mu).filter fun p ↦ p.2 = T).card =
      Nat.card {S : BoundedSSYT ℓ (ofPartition lam) // BoundedSSYT.weight S = d} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; refine card_bij (fun p _ ↦ p.1)
      (fun p hp ↦ mem_filter.mpr ⟨mem_univ _, Finsupp.ext fun i ↦ by
        rcases mem_filter.mp hp with ⟨hpB, rfl⟩; rw [BoundedSSYT.weight_apply]
        exact Int.natCast_inj.mp (((mem_pairSetKKInvSym.mp hpB).2 i).trans (hc i).symm)⟩)
      (fun _ h₁ _ h₂ h ↦ Prod.ext h ((mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm))
      (fun S hS ↦ ⟨(S, T), mem_filter.mpr ⟨mem_pairSetKKInvSym.mpr ⟨hpos, fun i ↦ by
        have hw := congrArg (fun f : Fin ℓ →₀ ℕ ↦ f i) (mem_filter.mp hS).2
        rw [BoundedSSYT.weight_apply] at hw; exact (congrArg Nat.cast hw).trans (hc i)⟩, rfl⟩,
        rfl⟩)
  have h1 := coeff_schurPoly_mapDomain (σ := Fin ℓ) (R := ℕ) lam
    (d.mapDomain (finCongr (Fintype.card_fin ℓ).symm))
  rw [← Finsupp.mapDomain_comp, show ((Fintype.equivFin (Fin ℓ)).symm ∘
    finCongr (Fintype.card_fin ℓ).symm) = g from rfl, coeff_schurPoly_eq_kostkaNumber ℕ lam hd2,
    show Finsupp.mapDomain Fin.val (d.mapDomain (finCongr (Fintype.card_fin ℓ).symm)) =
      Finsupp.mapDomain Fin.val d from by rw [← Finsupp.mapDomain_comp]; rfl,
    ← BoundedSSYT.card_weight_eq] at h1
  refine ⟨weightPartition d2 hd2, ?_, hcard1.trans (Nat.cast_injective h1.symm)⟩
  have hf (l : List ℤ) (hl : ∀ x ∈ l, 0 ≤ x) :
      (NSym.flattenIntList l).map PNat.val = (l.filter (0 < ·)).map Int.toNat := by
    induction l with | nil => rfl | cons a l ih =>
      have hl1 := fun x hx ↦ hl x (List.mem_cons_of_mem a hx); by_cases ha : 0 < a
      · rw [NSym.flattenIntList_cons_pos ha, List.map_cons,
          List.filter_cons_of_pos (by simp [ha]), List.map_cons, ih hl1]; rfl
      · obtain rfl : a = 0 := by have := hl a List.mem_cons_self; omega
        simp [NSym.flattenIntList_cons_nonpos, ih hl1]
  have he1 : d.support = (univ.filter fun i : Fin ℓ ↦ 0 < T.delta i).map T.perm.toEmbedding := by
    ext i; simp only [Finsupp.mem_support_iff, mem_map, mem_filter, mem_univ, true_and]
    exact ⟨fun h ↦ ⟨T.perm.symm i, by have := hc i; rw [deltaInvContent_apply] at this; omega,
      T.perm.apply_symm_apply i⟩, fun ⟨j, hj, hij⟩ ↦ by
      have := hc i; rw [deltaInvContent_apply, T.perm.symm_apply_eq.mpr hij.symm] at this; omega⟩
  have hs2 : d2.support = d.support.map g.toEmbedding := by
    ext x; simp [d2, ← Finsupp.equivMapDomain_eq_mapDomain]
  have hpart1 : d2.support.val.map d2 = d.support.val.map d := by
    rw [hs2, map_val, Multiset.map_map]
    exact Multiset.map_congr rfl fun x _ ↦ by
      simp [d2, Finsupp.mapDomain_apply_of_injective g.injective]
  have hpart2 : d.support.val.map d =
      ((univ.filter fun i : Fin ℓ ↦ 0 < T.delta i).val).map fun j ↦ (T.delta j).toNat := by
    rw [he1, map_val, Multiset.map_map]
    refine Multiset.map_congr rfl fun j _ ↦ ?_
    have hdj := hc (T.perm j)
    rw [deltaInvContent_apply, T.perm.symm_apply_apply] at hdj
    change d (T.perm j) = (T.delta j).toNat
    omega
  have hfilt : (univ.filter fun i : Fin ℓ ↦ 0 < T.delta i).val =
      ↑((List.finRange ℓ).filter fun j ↦ decide (0 < T.delta j)) := by
    rw [filter_val, Fin.univ_def, Multiset.filter_coe]
  have hpart3 : (T.content.map PNat.val : Multiset ℕ) =
      ↑(((List.finRange ℓ).filter fun j ↦ decide (0 < T.delta j)).map
        fun j ↦ (T.delta j).toNat) := by
    rw [T.content_def, NSym.flattenIntSeq_def,
      hf _ (fun x hx ↦ by rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩; exact hpos i),
      List.ofFn_eq_map, List.filter_map, List.map_map]
    rfl
  rw [weightPartition_parts, hpart1, hpart2, hfilt, Multiset.map_coe, hpart3]
/-- Expansion of the signed sum over `pairSetKKInvSym lam mu` via `thcSymInvMatrix`. -/
theorem sum_sgn_pairSetKKInvSym_eq_mul_thcSymInv {n : ℕ} (lam mu : n.Partition) :
    ∑ p ∈ pairSetKKInvSym lam mu, (p.2.sgn : ℤ) =
      ∑ gamma : n.Partition, (kostkaNumber lam gamma : ℤ) * thcSymInvMatrix n gamma mu := by
  classical let thcN := univ.filter fun T : THC (partitionToComp mu) ↦ ∀ i, 0 ≤ T.delta i
  let f (α : List ℕ+) : ℤ := ∑ T ∈ thcSet α (partitionToComp mu),
    ((pairSetKKInvSym lam mu).filter fun p ↦ p.2 = T).card * (T.sgn : ℤ)
  have hmap₁ : ∀ p ∈ pairSetKKInvSym lam mu, p.2 ∈ thcN :=
    fun _ hp ↦ mem_filter.mpr ⟨mem_univ _, (mem_pairSetKKInvSym.mp hp).1⟩
  have hmap₂ : ∀ T ∈ thcN, T.content ∈ NSym.compsOfWeight n := fun T hT ↦
    NSym.mem_compsOfWeight_iff.mpr ((compWeight_eq_of_mem_thcSet ((mem_thcSet_iff _ _ T).mpr
      ⟨(mem_filter.mp hT).2, rfl⟩)).trans (compWeight_partitionToComp mu))
  rw [← sum_fiberwise_of_maps_to hmap₁, ← sum_fiberwise_of_maps_to hmap₂]
  refine (sum_congr rfl fun α _ ↦ ?_).trans ?_ (b := ∑ α ∈ NSym.compsOfWeight n, f α)
  · rw [show thcN.filter (fun T ↦ T.content = α) = thcSet α (partitionToComp mu) from by
      ext T; simp [thcN, mem_thcSet_iff]]
    exact sum_congr rfl fun T _ ↦ by
      rw [sum_congr rfl (fun _ hp ↦ by rw [(mem_filter.mp hp).2]), sum_const, nsmul_eq_mul]
  · symm; calc ∑ gamma : n.Partition, (kostkaNumber lam gamma : ℤ) * thcSymInvMatrix n gamma mu
      _ = ∑ gamma : n.Partition, ∑ α ∈ (NSym.compsOfWeight n).filter
            (fun α ↦ (decComp α).parts = gamma.parts), f α := sum_congr rfl fun gamma _ ↦ by
          rw [thcSymInvMatrix_apply, mul_sum]; refine sum_congr rfl fun α hα ↦ ?_
          rw [thcSignedCard_def, mul_sum]; exact sum_congr rfl fun T hT ↦ by
            obtain ⟨hpos, rfl⟩ := (mem_thcSet_iff α _ T).mp hT
            obtain ⟨g', hg', hcard⟩ := card_fiber_eq_kostka_exists lam mu hpos
            obtain rfl : g' = gamma := Nat.Partition.ext
              (hg'.trans (decComp_parts _ ▸ (mem_filter.mp hα).2))
            rw [hcard]
      _ = ∑ α ∈ NSym.compsOfWeight n, ∑ gamma : n.Partition,
            if (decComp α).parts = gamma.parts then f α else 0 := by
          simp_rw [sum_filter]; exact sum_comm
      _ = ∑ α ∈ NSym.compsOfWeight n, f α := sum_congr rfl fun α hα ↦ by
          let g₀ : n.Partition := ⟨(decComp α).parts, (decComp α).parts_pos,
            (decComp α).parts_sum.trans (NSym.mem_compsOfWeight_iff.mp hα)⟩
          rw [sum_eq_single g₀ (fun g _ hne ↦ ite_eq_right fun e ↦ hne (Nat.Partition.ext e.symm))
            (fun hnot ↦ absurd (mem_univ g₀) hnot), ite_eq_left rfl]
/-- **Signed pair-set formula for $(K K^{-1})_{\lambda,\mu}$**. -/
theorem kostkaMatrix_mul_inv_eq_sum_pairSetKKInvSym {n : ℕ} (lam mu : n.Partition) :
    ((kostkaMatrix n * (kostkaMatrix n)⁻¹) lam mu : ℤ) =
      ∑ p ∈ pairSetKKInvSym lam mu, (p.2.sgn : ℤ) := by
  rw [sum_sgn_pairSetKKInvSym_eq_mul_thcSymInv, Matrix.mul_apply,
    inv_kostkaMatrix_eq_thcSymInvMatrix]
  exact sum_congr rfl fun gamma _ ↦ by rw [kostkaMatrix_apply]
/-- Bounded highest-weight tableau of shape `ofPartition lam`. -/
def highestWeightBoundedSSYT {n : ℕ} (lam : n.Partition) :
    BoundedSSYT (partitionToComp lam).length (ofPartition lam) :=
  ⟨highestWeight (ofPartition lam), fun _ _ hc ↦ by
    rw [highestWeight_apply, ite_eq_left hc, length_partitionToComp, ← colLen_zero_ofPartition]
    exact lt_colLen_zero_of_mem hc⟩
private lemma list_take_perm_le (l₁ l₂ : List ℕ) (hp : l₁.Perm l₂)
    (hs : l₂.Pairwise (· ≥ ·)) (k : ℕ) : (l₁.take k).sum ≤ (l₂.take k).sum := by
  have hmono : ∀ (a : ℕ) (l : List ℕ) (m : ℕ), l.Pairwise (· ≥ ·) → (∀ x ∈ l, x ≤ a) →
      (l.take m).sum ≤ ((a :: l).take m).sum := by
    intro a l m hl ha; induction m generalizing a l with | zero => simp | succ m ih =>
      cases l with | nil => simp | cons b ls =>
        rcases List.pairwise_cons.mp hl with ⟨hb, hls⟩
        simpa [List.take_succ_cons, List.sum_cons] using add_le_add
          (ha b List.mem_cons_self) (ih b ls hls hb)
  have hsub : ∀ {s t : List ℕ}, s.Sublist t → t.Pairwise (· ≥ ·) →
      s.sum ≤ (t.take s.length).sum := by
    intro s t hst; induction hst with
    | slnil => intro _; simp
    | cons a _ ih => intro ht; rcases List.pairwise_cons.mp ht with ⟨ha, ht'⟩
                     exact (ih ht').trans (hmono a _ _ ht' ha)
    | cons_cons a _ ih => intro ht; rcases List.pairwise_cons.mp ht with ⟨_, ht'⟩
                          simpa [List.take_succ_cons, List.sum_cons] using ih ht'
  obtain ⟨s, hsp, hs_sub⟩ := (List.take_sublist k l₁).subperm.trans hp.subperm
  rw [← hsp.sum_eq]; refine (hsub hs_sub hs).trans ?_
  have hslen : s.length ≤ k := hsp.length_eq.le.trans (List.length_take_le k l₁)
  rw [← min_eq_left hslen, ← List.take_take]
  exact (List.take_sublist s.length _).sum_le_sum (fun _ _ ↦ Nat.zero_le _)
/-- Diagonal uniqueness on $B_{\lambda,\lambda}$: `pairSetKKInvSym lam lam` is a singleton. -/
theorem pairSetKKInvSym_self_eq_singleton {n : ℕ} (lam : n.Partition) :
    pairSetKKInvSym lam lam = {(highestWeightBoundedSSYT lam, permToTHC _ 1)} := by
  have h1s : (1 : Equiv.Perm (Fin (partitionToComp lam).length)).symm = 1 := rfl
  rw [eq_singleton_iff_unique_mem]; refine ⟨mem_pairSetKKInvSym_iff_content.mpr fun i ↦ ?_,
    fun ⟨S, T⟩ hp ↦ ?_⟩
  · change ((highestWeight _).content i.1 : ℤ) = _
    rw [content_highestWeight, deltaInvContent_apply, (permToTHC _ 1).delta_eq, perm_permToTHC,
      h1s]; simp [partitionToComp_getElem_eq_rowLen lam i.1 i.2]
  · have hpos := (mem_pairSetKKInvSym.mp hp).1
    have hTm : T ∈ thcSet T.content _ := (mem_thcSet_iff _ _ T).mpr ⟨hpos, rfl⟩
    obtain ⟨gamma, hg_parts, hcard⟩ := card_fiber_eq_kostka_exists lam lam hpos
    have hkn : kostkaNumber lam gamma ≠ 0 := by
      rw [← hcard]; exact (card_pos.mpr ⟨(S, T),
        (mem_filter (p := fun p ↦ p.2 = T)).mpr ⟨hp, rfl⟩⟩).ne'
    have hperm : (T.content.map PNat.val).Perm (gamma.parts.sort (· ≥ ·)) := by
      rw [← Multiset.coe_eq_coe, hg_parts, Multiset.sort_eq]
    have hdom_ac : CompDominates (partitionToComp lam) T.content := (compDominates_iff _ _).mpr
      fun k ↦ by rw [map_val_partitionToComp, rowLens_ofPartition_eq_sort_parts]
                 exact (list_take_perm_le _ _ hperm (gamma.parts.pairwise_sort _) k).trans
                   (Nat.Partition.dominates_iff.mp (dominates_of_kostkaNumber_ne_zero hkn) k)
    have hT_eq : T = permToTHC _ 1 := (thc_self_unique (partitionToComp lam) ▸ mem_singleton).mp
      ((mem_thcSet_iff _ _ T).mpr ⟨hpos, compLexGe_antisymm
        (((compDominates_iff _ _).mpr (sum_take_le_of_thc hTm)).compLexGe) hdom_ac.compLexGe⟩)
    subst hT_eq; refine Prod.ext (Subtype.ext (eq_highestWeight_of_content_eq_rowLen
      (funext fun k ↦ ?_))) rfl
    by_cases hk : k < (partitionToComp lam).length
    · have hc := (mem_pairSetKKInvSym.mp hp).2 ⟨k, hk⟩
      rw [deltaInvContent_apply, (permToTHC _ 1).delta_eq, perm_permToTHC, h1s] at hc
      simp only [Equiv.Perm.coe_one, id_eq, add_sub_cancel_right] at hc
      exact (Int.natCast_inj.mp hc).trans (partitionToComp_getElem_eq_rowLen lam k hk)
    · rw [BoundedSSYT.content_eq_zero S (Nat.le_of_not_lt hk)]
      exact (rowLen_eq_zero_of_colLen_le (by
        simpa [colLen_zero_ofPartition, length_partitionToComp] using Nat.le_of_not_lt hk)).symm
@[simp] theorem sum_sgn_pairSetKKInvSym_self {n : ℕ} (lam : n.Partition) :
    ∑ p ∈ pairSetKKInvSym lam lam, (p.2.sgn : ℤ) = 1 := by
  rw [pairSetKKInvSym_self_eq_singleton, sum_singleton, sgn_permToTHC_one]; rfl
end PairSetSym

/-! ### Row Maxima `rowMaxSym` and Prefix-Identity Characterization -/
section RowMaxSym
variable {n M : ℕ} {lam mu : n.Partition}
private lemma rowLen_pos_of_fin (lam : n.Partition) (i : Fin (partitionToComp lam).length) :
    0 < (ofPartition lam).rowLen i.1 :=
  partitionToComp_getElem_eq_rowLen lam i.1 i.2 ▸ ((partitionToComp lam)[i]).pos
private lemma lastCol_mem_ofPartition (lam : n.Partition) (i : Fin (partitionToComp lam).length) :
    (i.1, (ofPartition lam).rowLen i.1 - 1) ∈ ofPartition lam :=
  mem_iff_lt_rowLen.mpr (Nat.pred_lt (rowLen_pos_of_fin lam i).ne')
/-- Largest entry $q_i$ in row `i` of `S : BoundedSSYT M (ofPartition lam)`. -/
def rowMaxSym (S : BoundedSSYT M (ofPartition lam)) (i : Fin (partitionToComp lam).length) : ℕ :=
  S.1 i.1 ((ofPartition lam).rowLen i.1 - 1)
theorem rowMaxSym_def (S : BoundedSSYT M (ofPartition lam)) :
    rowMaxSym S = fun i ↦ S.1 i.1 ((ofPartition lam).rowLen i.1 - 1) := by rfl
@[simp] theorem rowMaxSym_apply (S : BoundedSSYT M (ofPartition lam))
    (i : Fin (partitionToComp lam).length) :
    rowMaxSym S i = S.1 i.1 ((ofPartition lam).rowLen i.1 - 1) := by rfl
theorem rowMaxSym_lt (S : BoundedSSYT M (ofPartition lam))
    (i : Fin (partitionToComp lam).length) : rowMaxSym S i < M :=
  S.2 _ _ (lastCol_mem_ofPartition lam i)
theorem entry_le_rowMaxSym (S : BoundedSSYT M (ofPartition lam))
    (i : Fin (partitionToComp lam).length) {j : ℕ} (hj : j < (ofPartition lam).rowLen i.1) :
    S.1 i.1 j ≤ rowMaxSym S i :=
  S.1.row_weak_of_le (Nat.le_pred_of_lt hj) (lastCol_mem_ofPartition lam i)
theorem entry_eq_of_rowMaxSym_eq {S : BoundedSSYT M (ofPartition lam)}
    {i : Fin (partitionToComp lam).length} (hq : rowMaxSym S i = i.1) {j : ℕ}
    (hj : j < (ofPartition lam).rowLen i.1) : S.1 i.1 j = i.1 :=
  le_antisymm ((entry_le_rowMaxSym S i hj).trans_eq hq) (le_entry S.1 (mem_iff_lt_rowLen.mpr hj))
/-- **Row-Maximum Identity Lemma**: if `(S, T) ∈ pairSetKKInvSym lam mu` satisfies
`rowMaxSym S i = i` for every row `i` of `lam`, then `lam = mu` and `T.perm = 1`. -/
theorem qis_give_lam_eq_mu_sym {S : BoundedSSYT (partitionToComp mu).length (ofPartition lam)}
    {T : THC (partitionToComp mu)} (hmem : (S, T) ∈ pairSetKKInvSym lam mu)
    (hq : ∀ i : Fin (partitionToComp lam).length, rowMaxSym S i = i.1) :
    lam = mu ∧ T.perm = 1 := by
  have hS_hw : S.1 = highestWeight (ofPartition lam) := by
    ext r c; by_cases hrc : (r, c) ∈ ofPartition lam
    · have hr : r < (partitionToComp lam).length := by
        simpa [colLen_zero_ofPartition, length_partitionToComp] using lt_colLen_zero_of_mem hrc
      rw [highestWeight_apply, ite_eq_left hrc]
      exact entry_eq_of_rowMaxSym_eq (hq ⟨r, hr⟩) (mem_iff_lt_rowLen.mp hrc)
    · rw [S.1.zeros hrc, highestWeight_apply, ite_eq_right hrc]
  have hdelta_lam (i : Fin (partitionToComp mu).length) :
      deltaInvContent T i = ((ofPartition lam).rowLen i.1 : ℤ) := by
    rw [← (mem_pairSetKKInvSym.mp hmem).2 i, hS_hw, content_highestWeight]
  have hperm_id : ∀ r : ℕ, ∀ hr : r < (partitionToComp mu).length, (T.perm ⟨r, hr⟩ : ℕ) = r := by
    intro r; induction r using Nat.strong_induction_on with | ind r ih =>
      intro hr; set i : Fin (partitionToComp mu).length := ⟨r, hr⟩
      have hge1 : r ≤ (T.perm i : ℕ) := by_contra fun hlt ↦ by
        have heq := congrArg Fin.val
          (T.perm.injective (Fin.ext (ih _ (Nat.lt_of_not_le hlt) (T.perm i).2).symm))
        change r = (T.perm i : ℕ) at heq; omega
      have hge2 : r ≤ (T.perm.symm i : ℕ) := by_contra fun hlt ↦ by
        have heq := ih _ (Nat.lt_of_not_le hlt) (T.perm.symm i).2
        rw [Fin.eta, Equiv.apply_symm_apply] at heq; change r = _ at heq; omega
      by_contra hne
      have hdec : deltaInvContent T (T.perm i) ≤ deltaInvContent T i := by
        rw [hdelta_lam i, hdelta_lam (T.perm i)]
        exact Nat.cast_le.mpr ((ofPartition lam).rowLen_anti r (T.perm i).1 hge1)
      have h1 : deltaInvContent T (T.perm i) =
          ((ofPartition mu).rowLen r : ℤ) + (T.perm i : ℕ) - r := by
        rw [deltaInvContent_apply, Equiv.symm_apply_apply, T.delta_eq i]
        change ((partitionToComp mu)[r].val : ℤ) + (T.perm i : ℕ) - r = _
        rw [partitionToComp_getElem_eq_rowLen]
      have h2 : deltaInvContent T i =
          ((ofPartition mu).rowLen (T.perm.symm i).1 : ℤ) + r - (T.perm.symm i : ℕ) := by
        rw [deltaInvContent_eq T i]
        change ((partitionToComp mu)[(T.perm.symm i).1].val : ℤ) + r - (T.perm.symm i : ℕ) = _
        rw [partitionToComp_getElem_eq_rowLen]
      have := (ofPartition mu).rowLen_anti r (T.perm.symm i).1 hge2; omega
  have hp1 : T.perm = 1 := Equiv.ext fun i ↦ Fin.ext (hperm_id i.1 i.2)
  have hrl : (ofPartition lam).rowLen = (ofPartition mu).rowLen := funext fun k ↦ by
    by_cases hk : k < (partitionToComp mu).length
    · have hsymm : T.perm.symm ⟨k, hk⟩ = ⟨k, hk⟩ := by rw [hp1]; rfl
      have hc := hdelta_lam ⟨k, hk⟩; rw [deltaInvContent_apply, T.delta_eq, hsymm, hp1] at hc
      change ((partitionToComp mu)[k].val : ℤ) + k - k = _ at hc
      rw [partitionToComp_getElem_eq_rowLen, add_sub_cancel_right] at hc
      exact Int.natCast_inj.mp hc.symm
    · have hge_mu : (ofPartition mu).colLen 0 ≤ k := by
        simpa [colLen_zero_ofPartition, length_partitionToComp] using Nat.le_of_not_lt hk
      have hge_lam : (ofPartition lam).colLen 0 ≤ k := by
        rw [colLen_zero_ofPartition, ← length_partitionToComp]
        exact (length_partitionToComp_le_of_pairCarrierSym (S, T)).trans (Nat.le_of_not_lt hk)
      rw [rowLen_eq_zero_of_colLen_le hge_lam, rowLen_eq_zero_of_colLen_le hge_mu]
  exact ⟨ofPartition_injective (by ext ⟨r, c⟩; simp only [mem_cells, mem_iff_lt_rowLen, hrl]),
    hp1⟩
/-- On `pairSetKKInvSym lam mu`, `rowMaxSym S i = i` holds for every row iff `lam = mu`. -/
theorem forall_rowMaxSym_eq_iff {S : BoundedSSYT (partitionToComp mu).length (ofPartition lam)}
    {T : THC (partitionToComp mu)} (hmem : (S, T) ∈ pairSetKKInvSym lam mu) :
    (∀ i : Fin (partitionToComp lam).length, rowMaxSym S i = i.1) ↔ lam = mu := by
  refine ⟨fun hq ↦ (qis_give_lam_eq_mu_sym hmem hq).1, fun heq ↦ ?_⟩; subst heq
  rcases Prod.ext_iff.mp ((pairSetKKInvSym_self_eq_singleton lam ▸ mem_singleton).mp hmem) with
    ⟨rfl, _⟩
  intro i; change highestWeight (ofPartition lam) i.1 _ = i.1
  rw [highestWeight_apply, ite_eq_left (lastCol_mem_ofPartition lam i)]
end RowMaxSym

/-! ### Row-by-Row Bender--Knuth Reflection, Leftmost Replacement, and Involution `chi` -/
section InvolutionChi
variable {n M : ℕ} {lam mu : n.Partition}
private def bkLower {μ : YoungDiagram} (T : SemistandardYoungTableau μ) (v i : ℕ) : ℕ :=
  max (T.rowCountLt i v) (T.rowCountLt (i + 1) (v + 2))
private def bkPrev {μ : YoungDiagram} (T : SemistandardYoungTableau μ) (v : ℕ) : ℕ → ℕ
  | 0 => T.rowCountLt 0 (v + 2) | i + 1 => T.rowCountLt i v
private def bkUpper {μ : YoungDiagram} (T : SemistandardYoungTableau μ) (v i : ℕ) : ℕ :=
  min (T.rowCountLt i (v + 2)) (bkPrev T v i)
private lemma bkLower_le {μ : YoungDiagram} (T : SemistandardYoungTableau μ) (v i : ℕ) :
    bkLower T v i ≤ T.rowCountLt i (v + 1) :=
  max_le (T.rowCountLt_mono i (Nat.le_succ v)) (T.rowCountLt_succ_le i (v + 1))
private lemma le_bkUpper {μ : YoungDiagram} (T : SemistandardYoungTableau μ) (v i : ℕ) :
    T.rowCountLt i (v + 1) ≤ bkUpper T v i :=
  le_min (T.rowCountLt_mono i (Nat.le_succ (v + 1))) (match i with
    | 0 => T.rowCountLt_mono 0 (Nat.le_succ (v + 1)) | k + 1 => T.rowCountLt_succ_le k v)
/-- Reflected row splitting point of the Bender--Knuth involution at letter `v`. -/
def bkSplit {μ : YoungDiagram} (T : SemistandardYoungTableau μ) (v i : ℕ) : ℕ :=
  bkLower T v i + bkUpper T v i - T.rowCountLt i (v + 1)
theorem isCut_bkSplit {μ : YoungDiagram} (T : SemistandardYoungTableau μ) (v : ℕ) :
    T.IsCut v (bkSplit T v) where
  le_cut i := by
    have := le_bkUpper T v i; have : T.rowCountLt i v ≤ bkLower T v i := le_max_left _ _
    dsimp [bkSplit]; omega
  cut_le i := by
    have := bkLower_le T v i; have := le_bkUpper T v i
    have : bkUpper T v i ≤ T.rowCountLt i (v + 2) := min_le_left _ _; dsimp [bkSplit]; omega
  succ_le_cut i := by
    have := le_bkUpper T v i; have : T.rowCountLt (i + 1) (v + 2) ≤ bkLower T v i :=
      le_max_right _ _; dsimp [bkSplit]; omega
  cut_succ_le i := by
    have := bkLower_le T v (i + 1); have := le_bkUpper T v (i + 1)
    have : bkUpper T v (i + 1) ≤ T.rowCountLt i v := min_le_right _ _; dsimp [bkSplit]; omega
private lemma bkLower_recut {μ : YoungDiagram} {T : SemistandardYoungTableau μ} {v : ℕ}
    {c : ℕ → ℕ} (hc : T.IsCut v c) (i : ℕ) : bkLower (T.recut v c hc) v i = bkLower T v i := by
  simp only [bkLower, rowCountLt_recut_of_le hc i le_rfl, rowCountLt_recut_of_ge hc (i + 1) le_rfl]
private lemma bkUpper_recut {μ : YoungDiagram} {T : SemistandardYoungTableau μ} {v : ℕ}
    {c : ℕ → ℕ} (hc : T.IsCut v c) (i : ℕ) : bkUpper (T.recut v c hc) v i = bkUpper T v i := by
  cases i with
  | zero => simp [bkUpper, bkPrev, rowCountLt_recut_of_ge hc 0 le_rfl]
  | succ k => simp [bkUpper, bkPrev, rowCountLt_recut_of_ge hc (k + 1) le_rfl,
      rowCountLt_recut_of_le hc k le_rfl]
private lemma isCut_of_recut {μ : YoungDiagram} {T : SemistandardYoungTableau μ} {v : ℕ}
    {c₁ c₂ : ℕ → ℕ} (h₁ : T.IsCut v c₁) (h₂ : (T.recut v c₁ h₁).IsCut v c₂) : T.IsCut v c₂ where
  le_cut i := by simpa [rowCountLt_recut_of_le h₁ i le_rfl] using h₂.le_cut i
  cut_le i := by simpa [rowCountLt_recut_of_ge h₁ i le_rfl] using h₂.cut_le i
  succ_le_cut i := by simpa [rowCountLt_recut_of_ge h₁ _ le_rfl] using h₂.succ_le_cut i
  cut_succ_le i := by simpa [rowCountLt_recut_of_le h₁ i le_rfl] using h₂.cut_succ_le i
/-- Standard row-by-row Bender--Knuth involution at letter `v` via `recut`. -/
@[expose] def rowBenderKnuth {μ : YoungDiagram} (T : SemistandardYoungTableau μ) (v : ℕ) :
    SemistandardYoungTableau μ := T.recut v (bkSplit T v) (isCut_bkSplit T v)
theorem rowBenderKnuth_def {μ : YoungDiagram} (T : SemistandardYoungTableau μ) (v : ℕ) :
    rowBenderKnuth T v = T.recut v (bkSplit T v) (isCut_bkSplit T v) := by rfl
@[simp] theorem rowBenderKnuth_rowBenderKnuth {μ : YoungDiagram}
    (T : SemistandardYoungTableau μ) (v : ℕ) : rowBenderKnuth (rowBenderKnuth T v) v = T := by
  have hcut_eq : bkSplit (rowBenderKnuth T v) v = fun i ↦ T.rowCountLt i (v + 1) := funext fun i ↦
    by have := bkLower_le T v i; have := le_bkUpper T v i; dsimp [bkSplit]
       rw [rowBenderKnuth_def, bkLower_recut, bkUpper_recut, rowCountLt_recut_succ]
       dsimp [bkSplit]; omega
  rw [rowBenderKnuth_def, rowBenderKnuth_def,
    recut_recut (isCut_bkSplit T v) (isCut_of_recut (isCut_bkSplit T v) (isCut_bkSplit _ v))]
  ext i j; conv_rhs => rw [← T.recut_rowCountLt v]
  simp only [recut_apply, ← rowBenderKnuth_def, hcut_eq]
theorem content_rowBenderKnuth {μ : YoungDiagram} (T : SemistandardYoungTableau μ) (v x : ℕ) :
    (rowBenderKnuth T v).content x = T.content (Equiv.swap v (v + 1) x) := by
  have hself : (rowBenderKnuth T v).content v = T.content (v + 1) := by
    rw [rowBenderKnuth_def, content_recut, content_succ_eq_sum]
    have hsum : ∑ i ∈ range (μ.colLen 0),
        (bkSplit T v i - T.rowCountLt i v + (T.rowCountLt i (v + 2) - bkPrev T v i)) =
        ∑ i ∈ range (μ.colLen 0), (T.rowCountLt (i + 1) (v + 2) - T.rowCountLt i v +
          (T.rowCountLt i (v + 2) - T.rowCountLt i (v + 1))) := sum_congr rfl fun i _ ↦ by
      have := le_bkUpper T v i; dsimp only [bkSplit, bkLower, bkUpper] at *; omega
    have hprev : ∑ i ∈ range (μ.colLen 0), (T.rowCountLt i (v + 2) - bkPrev T v i) =
        ∑ i ∈ range (μ.colLen 0), (T.rowCountLt (i + 1) (v + 2) - T.rowCountLt i v) := by
      cases hM : μ.colLen 0 with | zero => simp | succ m =>
        rw [sum_range_succ' _ m, sum_range_succ _ m,
          T.rowCountLt_eq_zero_of_colLen_le (le_of_eq hM) (v + 2)]; simp [bkPrev]
    rw [sum_add_distrib, sum_add_distrib, hprev] at hsum; omega
  rcases eq_or_ne x v with rfl | hxv; · rw [Equiv.swap_apply_left, hself]
  rcases eq_or_ne x (v + 1) with rfl | hxv1
  · rw [Equiv.swap_apply_right]; have := content_recut_add (isCut_bkSplit T v)
    rw [← rowBenderKnuth_def, hself] at this; omega
  · rw [Equiv.swap_apply_of_ne_of_ne hxv hxv1]
    exact content_recut_of_ne (isCut_bkSplit T v) hxv hxv1
/-- Smallest row `m : Fin (partitionToComp lam).length` where `rowMaxSym S m ≠ m`. -/
noncomputable def minViolatingRowSym (S : BoundedSSYT M (ofPartition lam))
    (h : ∃ i : Fin (partitionToComp lam).length, rowMaxSym S i ≠ i.1) :
    Fin (partitionToComp lam).length :=
  have hN : ∃ i, ∃ hi : i < (partitionToComp lam).length, rowMaxSym S ⟨i, hi⟩ ≠ i :=
    let ⟨i, hi⟩ := h; ⟨i.1, i.2, hi⟩
  ⟨Nat.find hN, (Nat.find_spec hN).1⟩
theorem minViolatingRowSym_spec (S : BoundedSSYT M (ofPartition lam))
    (h : ∃ i : Fin (partitionToComp lam).length, rowMaxSym S i ≠ i.1) :
    rowMaxSym S (minViolatingRowSym S h) ≠ (minViolatingRowSym S h).1 :=
  (Nat.find_spec (p := fun i ↦ ∃ hi : i < (partitionToComp lam).length, rowMaxSym S ⟨i, hi⟩ ≠ i)
    _).2
theorem minViolatingRowSym_min (S : BoundedSSYT M (ofPartition lam))
    (h : ∃ i : Fin (partitionToComp lam).length, rowMaxSym S i ≠ i.1)
    {i : Fin (partitionToComp lam).length} (hi : i < minViolatingRowSym S h) :
    rowMaxSym S i = i.1 := by_contra fun hn ↦ Nat.find_min
  (p := fun j ↦ ∃ hj : j < (partitionToComp lam).length, rowMaxSym S ⟨j, hj⟩ ≠ j) _ hi ⟨i.2, hn⟩
theorem minViolatingRowSym_lt_rowMaxSym (S : BoundedSSYT M (ofPartition lam))
    (h : ∃ i : Fin (partitionToComp lam).length, rowMaxSym S i ≠ i.1) :
    (minViolatingRowSym S h).1 < rowMaxSym S (minViolatingRowSym S h) := by
  have := le_entry S.1 (lastCol_mem_ofPartition lam (minViolatingRowSym S h))
  have := minViolatingRowSym_spec S h; rw [rowMaxSym_apply] at *; omega
private lemma rowCountLt_eq_card_filter {μ : YoungDiagram} (T : SemistandardYoungTableau μ)
    (r x : ℕ) : T.rowCountLt r x = ((range (μ.rowLen r)).filter fun c ↦ T r c < x).card := by
  have h := congrArg Finset.card (T.filter_lt_eq_range r x); rw [card_range] at h; exact h.symm
private lemma rowCountLt_of_lt_minViolatingRowSym (S : BoundedSSYT M (ofPartition lam))
    (h : ∃ i : Fin (partitionToComp lam).length, rowMaxSym S i ≠ i.1) {r x : ℕ}
    (hr : r < (minViolatingRowSym S h).1) (hrx : r < x) :
    S.1.rowCountLt r x = (ofPartition lam).rowLen r := by
  have hq := minViolatingRowSym_min S h (i := ⟨r, hr.trans (minViolatingRowSym S h).2⟩) hr
  rw [rowCountLt_eq_card_filter, filter_true_of_mem fun j hj ↦ by
    rw [entry_eq_of_rowMaxSym_eq hq (mem_range.mp hj)]; exact hrx, card_range]
private lemma rowCountLt_rowMaxSym_lt_rowLen (S : BoundedSSYT M (ofPartition lam))
    (i : Fin (partitionToComp lam).length) :
    S.1.rowCountLt i.1 (rowMaxSym S i) < (ofPartition lam).rowLen i.1 :=
  lt_of_le_of_ne (S.1.rowCountLt_le_rowLen _ _) fun heq ↦ by
    have hj := Nat.pred_lt (rowLen_pos_of_fin lam i).ne'
    exact lt_irrefl _ ((S.1.lt_rowCountLt_iff hj).mp (heq.symm ▸ hj))
private lemma rowCountLt_rowMaxSym_succ_eq_rowLen (S : BoundedSSYT M (ofPartition lam))
    (i : Fin (partitionToComp lam).length) :
    S.1.rowCountLt i.1 (rowMaxSym S i + 1) = (ofPartition lam).rowLen i.1 := by
  rw [rowCountLt_eq_card_filter, filter_true_of_mem fun j hj ↦
    Nat.lt_succ_of_le (entry_le_rowMaxSym S i (mem_range.mp hj)), card_range]
/-- Column `S.1.rowCountLt i.1 (rowMaxSym S i)` is the leftmost occurrence of `rowMaxSym S i`
in row `i` of `S`. -/
theorem leftmost_rowMaxSym_spec (S : BoundedSSYT M (ofPartition lam))
    (i : Fin (partitionToComp lam).length) : let c₀ := S.1.rowCountLt i.1 (rowMaxSym S i)
    (i.1, c₀) ∈ ofPartition lam ∧ S.1 i.1 c₀ = rowMaxSym S i ∧
      ∀ j < c₀, S.1 i.1 j < rowMaxSym S i := by
  intro c₀; have hc₀ := rowCountLt_rowMaxSym_lt_rowLen S i
  exact ⟨mem_iff_lt_rowLen.mpr hc₀, le_antisymm (entry_le_rowMaxSym S i hc₀)
    (Nat.le_of_not_lt fun hlt ↦ lt_irrefl c₀ ((S.1.lt_rowCountLt_iff hc₀).mpr hlt)),
    fun j hj ↦ (S.1.lt_rowCountLt_iff (hj.trans hc₀)).mp hj⟩
private noncomputable def replaceLeftmostCut (S : BoundedSSYT M (ofPartition lam))
    (h : ∃ i : Fin (partitionToComp lam).length, rowMaxSym S i ≠ i.1) (r : ℕ) : ℕ :=
  let m := minViolatingRowSym S h
  if r = m.1 then S.1.rowCountLt r (rowMaxSym S m) + 1 else S.1.rowCountLt r (rowMaxSym S m)
private lemma isCut_replaceLeftmostCut (S : BoundedSSYT M (ofPartition lam))
    (h : ∃ i : Fin (partitionToComp lam).length, rowMaxSym S i ≠ i.1) :
    S.1.IsCut (rowMaxSym S (minViolatingRowSym S h) - 1) (replaceLeftmostCut S h) := by
  set m := minViolatingRowSym S h; set q := rowMaxSym S m
  have hmq : m.1 < q := minViolatingRowSym_lt_rowMaxSym S h
  have hv1 : (q - 1) + 1 = q := by omega
  have hv2 : (q - 1) + 2 = q + 1 := by omega
  have hcut (r : ℕ) : replaceLeftmostCut S h r =
      if r = m.1 then S.1.rowCountLt r q + 1 else S.1.rowCountLt r q := rfl
  refine ⟨fun r ↦ ?_, fun r ↦ ?_, fun r ↦ ?_, fun r ↦ ?_⟩
  · rw [hcut]; have := S.1.rowCountLt_mono r (show q - 1 ≤ q by omega); split <;> omega
  · rw [hcut, hv2]; by_cases hrm : r = m.1
    · rw [ite_eq_left hrm]; subst hrm
      have h1 : S.1.rowCountLt m.1 q < (ofPartition lam).rowLen m.1 :=
        rowCountLt_rowMaxSym_lt_rowLen S m
      have h2 : S.1.rowCountLt m.1 (q + 1) = (ofPartition lam).rowLen m.1 :=
        rowCountLt_rowMaxSym_succ_eq_rowLen S m
      omega
    · rw [ite_eq_right hrm]; exact S.1.rowCountLt_mono r (Nat.le_succ q)
  · rw [hcut, hv2]; have := S.1.rowCountLt_succ_le r q; split <;> omega
  · rw [hcut]; by_cases hrm : r + 1 = m.1
    · rw [ite_eq_left hrm]; have hrl : r < m.1 := by omega
      rw [rowCountLt_of_lt_minViolatingRowSym S h hrl (by omega)]
      have hlt : S.1.rowCountLt m.1 q < (ofPartition lam).rowLen m.1 :=
        rowCountLt_rowMaxSym_lt_rowLen S m
      have := (ofPartition lam).rowLen_anti r m.1 hrl.le; rw [hrm]; omega
    · rw [ite_eq_right hrm, ← hv1]; exact S.1.rowCountLt_succ_le r (q - 1)
/-- Semistandard Young tableau obtained by replacing the leftmost occurrence of $q_m$ in row $m$
of `S` with $q_m - 1$. -/
noncomputable def replaceLeftmostSSYT (S : BoundedSSYT M (ofPartition lam))
    (h : ∃ i : Fin (partitionToComp lam).length, rowMaxSym S i ≠ i.1) :
    SemistandardYoungTableau (ofPartition lam) := S.1.recut
  (rowMaxSym S (minViolatingRowSym S h) - 1) (replaceLeftmostCut S h) (isCut_replaceLeftmostCut S h)
theorem replaceLeftmostSSYT_apply (S : BoundedSSYT M (ofPartition lam))
    (h : ∃ i : Fin (partitionToComp lam).length, rowMaxSym S i ≠ i.1) (r c : ℕ) :
    replaceLeftmostSSYT S h r c = if r = (minViolatingRowSym S h).1 ∧ c =
      S.1.rowCountLt (minViolatingRowSym S h).1 (rowMaxSym S (minViolatingRowSym S h)) then
        rowMaxSym S (minViolatingRowSym S h) - 1 else S.1 r c := by
  set m := minViolatingRowSym S h; set q := rowMaxSym S m
  have hmq : m.1 < q := minViolatingRowSym_lt_rowMaxSym S h
  change S.1.recut (q - 1) (replaceLeftmostCut S h) (isCut_replaceLeftmostCut S h) r c = _
  by_cases hrc : r = m.1 ∧ c = S.1.rowCountLt m.1 q
  · rcases hrc with ⟨rfl, rfl⟩; have hsp := leftmost_rowMaxSym_spec S m
    have hin : S.1.InBlock (q - 1) m.1 (S.1.rowCountLt m.1 q) :=
      (S.1.inBlock_def _ _ _).mpr ⟨hsp.1, by rw [hsp.2.1]; omega, by rw [hsp.2.1]; omega⟩
    rw [ite_eq_left ⟨rfl, rfl⟩, recut_apply_of_inBlock _ hin,
      ite_eq_left (by dsimp [replaceLeftmostCut]; rw [ite_eq_left rfl]; exact Nat.lt_succ_self _)]
  · rw [ite_eq_right hrc]; by_cases hin : S.1.InBlock (q - 1) r c
    · rw [recut_apply_of_inBlock _ hin]; rcases (S.1.inBlock_def _ _ _).mp hin with ⟨hc, _, _⟩
      have hiff := S.1.lt_rowCountLt_iff (x := q) (mem_iff_lt_rowLen.mp hc)
      have hce : c < replaceLeftmostCut S h r ↔ c < S.1.rowCountLt r q := by
        by_cases hrm : r = m.1
        · subst hrm; have hcm : replaceLeftmostCut S h m.1 = S.1.rowCountLt m.1 q + 1 := by
            dsimp [replaceLeftmostCut]; exact ite_eq_left rfl
          have hne : c ≠ S.1.rowCountLt m.1 q := fun e ↦ hrc ⟨rfl, e⟩; rw [hcm]; omega
        · have hcr : replaceLeftmostCut S h r = S.1.rowCountLt r q := by
            dsimp [replaceLeftmostCut]; exact ite_eq_right hrm
          rw [hcr]
      by_cases hlt : c < replaceLeftmostCut S h r <;> [rw [ite_eq_left hlt]; rw [ite_eq_right hlt]]
        <;> [have := hce.mp hlt; have := mt hce.mpr hlt] <;> omega
    · exact recut_apply_of_not_inBlock _ hin
/-- Sign-reversing involution $\chi_{\lambda,\mu}$ on `pairSetKKInvSym lam mu` with repaired
branching on `∃ i, rowMaxSym S i ≠ i`. -/
noncomputable def chi (lam mu : n.Partition) (x : PairCarrierSym lam mu) : PairCarrierSym lam mu :=
  by classical exact if _hx : x ∈ pairSetKKInvSym lam mu then
    if h : ∃ i : Fin (partitionToComp lam).length, rowMaxSym x.1 i ≠ i.1 then
      let m := minViolatingRowSym x.1 h; let q := rowMaxSym x.1 m; let v := q - 1
      have hmq : m.1 < q := minViolatingRowSym_lt_rowMaxSym x.1 h
      have hq_lt : q < (partitionToComp mu).length := rowMaxSym_lt x.1 m
      have hv_lt : v < (partitionToComp mu).length := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hq_lt
      (⟨rowBenderKnuth (replaceLeftmostSSYT x.1 h) v, fun r c hrc ↦ by
        change (replaceLeftmostSSYT x.1 h).recut v _ _ r c < _; rw [recut_apply]
        by_cases hin : (replaceLeftmostSSYT x.1 h).InBlock v r c
        · rw [ite_eq_left hin]; split <;> omega
        · rw [ite_eq_right hin, replaceLeftmostSSYT_apply]
          split <;> [exact hv_lt; exact x.1.2 r c hrc]⟩,
       permToTHC _ (Equiv.swap ⟨v, hv_lt⟩ ⟨q, hq_lt⟩ * x.2.perm))
    else x
  else x
theorem chi_of_not_mem {x : PairCarrierSym lam mu} (hx : x ∉ pairSetKKInvSym lam mu) :
    chi lam mu x = x := by classical rw [chi, dite_eq_right hx]
theorem chi_of_forall_eq {x : PairCarrierSym lam mu}
    (hq : ∀ i : Fin (partitionToComp lam).length, rowMaxSym x.1 i = i.1) : chi lam mu x = x := by
  classical by_cases hx : x ∈ pairSetKKInvSym lam mu
  · rw [chi, dite_eq_left hx, dite_eq_right (fun ⟨i, hi⟩ ↦ hi (hq i))]
  · exact chi_of_not_mem hx
/-- Fixed-point property of `chi` when `lam = mu`. -/
theorem chi_self (heq : lam = mu) (x : PairCarrierSym lam mu) : chi lam mu x = x := by
  classical by_cases hx : x ∈ pairSetKKInvSym lam mu
  · exact chi_of_forall_eq ((forall_rowMaxSym_eq_iff hx).mpr heq)
  · exact chi_of_not_mem hx
theorem chi_perm {S : BoundedSSYT (partitionToComp mu).length (ofPartition lam)}
    {T : THC (partitionToComp mu)} (hx : (S, T) ∈ pairSetKKInvSym lam mu)
    (h : ∃ i : Fin (partitionToComp lam).length, rowMaxSym S i ≠ i.1) :
    (chi lam mu (S, T)).2.perm = Equiv.swap ⟨rowMaxSym S (minViolatingRowSym S h) - 1,
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) (rowMaxSym_lt S _)⟩
        ⟨rowMaxSym S (minViolatingRowSym S h), rowMaxSym_lt S _⟩ * T.perm := by
  classical rw [chi, dite_eq_left hx, dite_eq_left h]; dsimp; rw [perm_permToTHC]
theorem chi_tab {S : BoundedSSYT (partitionToComp mu).length (ofPartition lam)}
    {T : THC (partitionToComp mu)} (hx : (S, T) ∈ pairSetKKInvSym lam mu)
    (h : ∃ i : Fin (partitionToComp lam).length, rowMaxSym S i ≠ i.1) :
    (chi lam mu (S, T)).1.1 =
      rowBenderKnuth (replaceLeftmostSSYT S h) (rowMaxSym S (minViolatingRowSym S h) - 1) := by
  classical rw [chi, dite_eq_left hx, dite_eq_left h]
/-- **Well-definedness of $\chi_{\lambda,\mu}$**: `chi lam mu` preserves $B_{\lambda,\mu}$. -/
theorem chi_mem_pairSetKKInvSym {x : PairCarrierSym lam mu} (hx : x ∈ pairSetKKInvSym lam mu) :
    chi lam mu x ∈ pairSetKKInvSym lam mu := by
  rcases x with ⟨S, T⟩; by_cases h : ∃ i : Fin (partitionToComp lam).length, rowMaxSym S i ≠ i.1
  swap; · rw [chi_of_forall_eq (by push Not at h; exact h)]; exact hx
  set m := minViolatingRowSym S h; set q := rowMaxSym S m; set v := q - 1
  have hmq : m.1 < q := minViolatingRowSym_lt_rowMaxSym S h; have hv1 : v + 1 = q := by omega
  have hq_lt : q < (partitionToComp mu).length := rowMaxSym_lt S m
  let vF : Fin (partitionToComp mu).length := ⟨v, by omega⟩
  let qF : Fin (partitionToComp mu).length := ⟨q, hq_lt⟩
  have hm_col : m.1 < (ofPartition lam).colLen 0 := by
    rw [colLen_zero_ofPartition, ← length_partitionToComp]; exact m.2
  have hcnt_v : (replaceLeftmostSSYT S h).content v = S.1.content v + 1 := by
    change (S.1.recut v (replaceLeftmostCut S h) (isCut_replaceLeftmostCut S h)).content v = _
    rw [content_recut, content_eq_sum, ← add_sum_erase _ _ (mem_range.mpr hm_col),
      ← add_sum_erase (range _) (fun r ↦ S.1.rowCountLt r (v + 1) - S.1.rowCountLt r v)
        (mem_range.mpr hm_col), show ∑ r ∈ (range _).erase m.1,
          (replaceLeftmostCut S h r - S.1.rowCountLt r v) = ∑ r ∈ (range _).erase m.1,
          (S.1.rowCountLt r (v + 1) - S.1.rowCountLt r v) from sum_congr rfl fun r hr ↦ by
        dsimp [replaceLeftmostCut]; rw [ite_eq_right (ne_of_mem_erase hr), hv1]]
    have hmo := S.1.rowCountLt_mono m.1 (show v ≤ q by omega)
    have hcm : replaceLeftmostCut S h m.1 = S.1.rowCountLt m.1 q + 1 := by
      dsimp [replaceLeftmostCut]; exact ite_eq_left rfl
    rw [hcm, hv1]; omega
  have hcnt_pos : 1 ≤ S.1.content q := content_apply _ _ ▸ card_pos.mpr
    ⟨(m.1, _), mem_filter.mpr ⟨(mem_cells _).mpr (lastCol_mem_ofPartition lam m), rfl⟩⟩
  have hcnt_q : (replaceLeftmostSSYT S h).content q = S.1.content q - 1 := by
    have hadd := content_recut_add (isCut_replaceLeftmostCut S h)
    change (replaceLeftmostSSYT S h).content v + (replaceLeftmostSSYT S h).content (v + 1) =
      S.1.content v + S.1.content (v + 1) at hadd; rw [hv1, hcnt_v] at hadd; omega
  refine mem_pairSetKKInvSym_iff_content.mpr fun i ↦ ?_
  have hT (k : Fin (partitionToComp mu).length) : (S.1.content k.1 : ℤ) =
      ((partitionToComp mu)[T.perm.symm k].val : ℤ) + (k : ℕ) - (T.perm.symm k : ℕ) :=
    deltaInvContent_eq T k ▸ (mem_pairSetKKInvSym.mp hx).2 k
  have hV (j : Fin (partitionToComp mu).length) (hje : Equiv.swap vF qF i = j) :
      deltaInvContent (chi lam mu (S, T)).2 i =
        ((partitionToComp mu)[T.perm.symm j].val : ℤ) + (i : ℕ) - (T.perm.symm j : ℕ) := by
    rw [deltaInvContent_apply, delta_eq, Equiv.apply_symm_apply,
      show (chi lam mu (S, T)).2.perm.symm i = T.perm.symm (Equiv.swap vF qF i) from by
        rw [chi_perm hx h, Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_swap], hje]
  rw [chi_tab hx h, content_rowBenderKnuth]; rcases eq_or_ne i vF with rfl | hiv
  · have := hT qF; rw [hV qF (Equiv.swap_apply_left _ _), Equiv.swap_apply_left (b := v + 1),
      hv1, hcnt_q]; dsimp [vF, qF] at this ⊢; omega
  rcases eq_or_ne i qF with rfl | hiq
  · have := hT vF; rw [hV vF (Equiv.swap_apply_right _ _), show qF.1 = v + 1 from hv1.symm,
      Equiv.swap_apply_right, hcnt_v]; dsimp [vF, qF] at this ⊢; omega
  · have hne1 : i.1 ≠ v := fun e ↦ hiv (Fin.ext e)
    have hne2 : i.1 ≠ v + 1 := fun e ↦ hiq (Fin.ext (e.trans hv1))
    rw [hV i (Equiv.swap_apply_of_ne_of_ne hiv hiq), Equiv.swap_apply_of_ne_of_ne hne1 hne2,
      show (replaceLeftmostSSYT S h).content i.1 = S.1.content i.1 from
        content_recut_of_ne (isCut_replaceLeftmostCut S h) hne1 hne2]; exact hT i
/-- **Sign-reversal of $\chi_{\lambda,\mu}$**: when `lam ≠ mu`, `chi lam mu` negates `T.sgn`. -/
theorem chi_sgn {x : PairCarrierSym lam mu} (hx : x ∈ pairSetKKInvSym lam mu) (hne : lam ≠ mu) :
    (chi lam mu x).2.sgn = -x.2.sgn := by
  rcases x with ⟨S, T⟩
  have h : ∃ i, rowMaxSym S i ≠ i.1 :=
    not_forall.mp fun hall ↦ hne ((forall_rowMaxSym_eq_iff hx).mp hall)
  have hmq := minViolatingRowSym_lt_rowMaxSym S h; rw [sgn_eq, chi_perm hx h, map_mul,
    Equiv.Perm.sign_swap (fun e ↦ by have := congrArg Fin.val e; dsimp at this; omega),
    ← sgn_eq]; simp
/-- **Involutivity of $\chi_{\lambda,\mu}$**: `chi lam mu` is an involution. -/
theorem chi_involutive (lam mu : n.Partition) : Function.Involutive (chi lam mu) := by
  rintro ⟨S, T⟩; by_cases hx : (S, T) ∈ pairSetKKInvSym lam mu
  swap; · rw [chi_of_not_mem hx, chi_of_not_mem hx]
  by_cases h : ∃ i : Fin (partitionToComp lam).length, rowMaxSym S i ≠ i.1
  swap; · push Not at h; have hf := chi_of_forall_eq (lam := lam) (mu := mu) (x := (S, T)) h
          rw [hf, hf]
  set m := minViolatingRowSym S h; set q := rowMaxSym S m; set v := q - 1
  have hmq : m.1 < q := minViolatingRowSym_lt_rowMaxSym S h
  have hv1 : v + 1 = q := by omega
  have hv2 : v + 2 = q + 1 := by omega
  let U := (chi lam mu (S, T)).1; let V := (chi lam mu (S, T)).2
  have hUV : (U, V) ∈ pairSetKKInvSym lam mu := chi_mem_pairSetKKInvSym hx
  have hU_cut : S.1.IsCut v (bkSplit (replaceLeftmostSSYT S h) v) :=
    isCut_of_recut (isCut_replaceLeftmostCut S h) (isCut_bkSplit (replaceLeftmostSSYT S h) v)
  have hU_recut : U.1 = S.1.recut v (bkSplit (replaceLeftmostSSYT S h) v) hU_cut :=
    (chi_tab hx h).trans (recut_recut (isCut_replaceLeftmostCut S h) hU_cut)
  have hU_succ (r : ℕ) : U.1.rowCountLt r (v + 1) =
      bkLower S.1 v r + bkUpper S.1 v r - replaceLeftmostCut S h r := by
    rw [hU_recut, rowCountLt_recut_succ]; dsimp only [bkSplit]
    rw [show replaceLeftmostSSYT S h = S.1.recut v (replaceLeftmostCut S h)
        (isCut_replaceLeftmostCut S h) from rfl,
      bkLower_recut, bkUpper_recut, rowCountLt_recut_succ]
  have hU_lt (i : Fin (partitionToComp lam).length) (him : i < m) : rowMaxSym U i = i.1 := by
    have hnot : ¬ S.1.InBlock v i.1 ((ofPartition lam).rowLen i.1 - 1) := by
      rw [inBlock_iff, rowCountLt_of_lt_minViolatingRowSym S h him (by omega)]
      exact fun ⟨hle, _⟩ ↦ absurd hle (not_le.mpr (Nat.pred_lt (rowLen_pos_of_fin lam i).ne'))
    rw [rowMaxSym_apply, hU_recut, recut_apply_of_not_inBlock _ hnot]
    exact minViolatingRowSym_min S h him
  have hbkU_m : bkUpper S.1 v m.1 = (ofPartition lam).rowLen m.1 := by
    have htop : S.1.rowCountLt m.1 (v + 2) = (ofPartition lam).rowLen m.1 :=
      hv2 ▸ rowCountLt_rowMaxSym_succ_eq_rowLen S m
    dsimp [bkUpper]; rw [htop]; refine min_eq_left ?_
    cases hm0 : m.1 with
    | zero => dsimp [bkPrev]; rw [← hm0, htop]
    | succ k => dsimp [bkPrev]; rw [rowCountLt_of_lt_minViolatingRowSym S h (by omega) (by omega)]
                exact (ofPartition lam).rowLen_anti k (k + 1) (Nat.le_succ k)
  have hU_cnt_v1 : U.1.rowCountLt m.1 (v + 1) = bkLower S.1 v m.1 +
      (ofPartition lam).rowLen m.1 - (S.1.rowCountLt m.1 (v + 1) + 1) := by
    rw [hU_succ, hbkU_m]; dsimp [replaceLeftmostCut]; rw [ite_eq_left rfl, hv1]
  have hlt_c : S.1.rowCountLt m.1 (v + 1) < (ofPartition lam).rowLen m.1 :=
    hv1 ▸ rowCountLt_rowMaxSym_lt_rowLen S m
  have hqUm : rowMaxSym U m = q := by
    have := bkLower_le S.1 v m.1
    have hU_v2 : U.1.rowCountLt m.1 (v + 2) = (ofPartition lam).rowLen m.1 := by
      rw [hU_recut, rowCountLt_recut_of_ge _ m.1 le_rfl, hv2]
      exact rowCountLt_rowMaxSym_succ_eq_rowLen S m
    have hj : (ofPartition lam).rowLen m.1 - 1 < (ofPartition lam).rowLen m.1 :=
      Nat.pred_lt (rowLen_pos_of_fin lam m).ne'
    have hle := (U.1.lt_rowCountLt_iff (x := v + 2) hj).mp (hU_v2.symm ▸ hj)
    refine le_antisymm (by rw [rowMaxSym_apply]; omega) (by_contra fun hlt ↦ ?_)
    have hall : U.1.rowCountLt m.1 (v + 1) = (ofPartition lam).rowLen m.1 := by
      rw [rowCountLt_eq_card_filter, filter_true_of_mem fun j hj' ↦
        lt_of_le_of_lt (entry_le_rowMaxSym U m (mem_range.mp hj')) (by omega), card_range]
    rw [hU_cnt_v1] at hall; omega
  have h' : ∃ i, rowMaxSym U i ≠ i.1 := ⟨m, by rw [hqUm]; exact minViolatingRowSym_spec S h⟩
  have hm' : minViolatingRowSym U h' = m := le_antisymm
    (by_contra fun hg ↦ minViolatingRowSym_spec S h
      (hqUm.symm.trans (minViolatingRowSym_min U h' (not_le.mp hg))))
    (by_contra fun hl ↦ minViolatingRowSym_spec U h' (hU_lt _ (not_le.mp hl)))
  have hq' : rowMaxSym U (minViolatingRowSym U h') = q := by rw [hm', hqUm]
  change chi lam mu (U, V) = (S, T)
  refine Prod.ext (Subtype.ext ?_) ((thcEquivPerm _).injective ?_)
  · rw [chi_tab hUV h', hq']
    have hcut_eq : replaceLeftmostCut U h' = bkSplit S.1 v := funext fun r ↦ by
      dsimp only [replaceLeftmostCut]; rw [hq', hm', ← hv1]; by_cases hrm : r = m.1
      · subst hrm; rw [ite_eq_left rfl, hU_cnt_v1]; dsimp [bkSplit]; rw [hbkU_m]
        have := bkLower_le S.1 v m.1; omega
      · rw [ite_eq_right hrm, hU_succ]; dsimp [bkSplit, replaceLeftmostCut]
        rw [ite_eq_right hrm, hv1]
    have hU'_eq : replaceLeftmostSSYT U h' = rowBenderKnuth S.1 v := by
      ext r c; have hrec := recut_apply (isCut_replaceLeftmostCut U h') r c
      change replaceLeftmostSSYT U h' r c = _ at hrec; rw [hq'] at hrec
      have heq_in : U.1.InBlock v r c ↔ S.1.InBlock v r c := by rw [hU_recut, inBlock_recut_iff]
      rw [hrec, rowBenderKnuth_def, recut_apply, hcut_eq]; by_cases hs : S.1.InBlock v r c
      · rw [ite_eq_left (heq_in.mpr hs), ite_eq_left hs]
      · rw [ite_eq_right (fun hu ↦ hs (heq_in.mp hu)), ite_eq_right hs, hU_recut,
          recut_apply_of_not_inBlock _ hs]
    rw [hU'_eq, rowBenderKnuth_rowBenderKnuth]
  · rw [thcEquivPerm_apply, thcEquivPerm_apply, chi_perm hUV h']
    rw [show Equiv.swap (⟨rowMaxSym U (minViolatingRowSym U h') - 1, _⟩ : Fin _) ⟨_, _⟩ =
        Equiv.swap ⟨v, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (rowMaxSym_lt S m)⟩
          ⟨q, rowMaxSym_lt S m⟩ from by congr 1 <;> exact Fin.ext (by dsimp only; rw [hq']),
      show V.perm = _ from chi_perm hx h, ← mul_assoc, Equiv.swap_mul_self, one_mul]
/-- **Combinatorial signed-sum cancellation on $B_{\lambda,\mu}$**. -/
theorem sum_sgn_pairSetKKInvSym_eq_ite (lam mu : n.Partition) :
    ∑ p ∈ pairSetKKInvSym lam mu, (p.2.sgn : ℤ) = if lam = mu then 1 else 0 := by
  by_cases hlm : lam = mu
  · subst hlm; rw [ite_eq_left rfl, sum_sgn_pairSetKKInvSym_self]
  · rw [ite_eq_right hlm]; simpa using Combinatorics.sum_sign_eq_zero_of_involutive (R := ℤ)
      (s := pairSetKKInvSym lam mu) (sgn := fun p ↦ p.2.sgn) (chi lam mu)
      (fun _ ↦ chi_mem_pairSetKKInvSym) (fun x _ ↦ chi_involutive lam mu x)
      (fun _ hx ↦ chi_sgn hx hlm)
/-- **Combinatorial Eğecioğlu--Remmel right-inverse identity** (`K K^{-1} = I`). -/
theorem combinatorial_kostka_mul_thcSymInv (lam mu : n.Partition) :
    ∑ nu : n.Partition, (kostkaNumber lam nu : ℤ) * thcSymInvMatrix n nu mu =
      if lam = mu then 1 else 0 :=
  (sum_sgn_pairSetKKInvSym_eq_mul_thcSymInv lam mu).symm.trans
    (sum_sgn_pairSetKKInvSym_eq_ite lam mu)
end InvolutionChi

/-! ### Sentinel Erratum Counterexample and Concrete Witness (`fig:KKinverseSYM-example`) -/
section Witnesses
/-- Literal 1-based row-selection rule of the symmetric row-labeling algorithm. -/
noncomputable def literalStep1RowSym {n M : ℕ} {lam : n.Partition}
    (S : BoundedSSYT M (ofPartition lam)) : ℕ :=
  if h : ∃ i : ℕ, ∃ hi : i < (partitionToComp lam).length, rowMaxSym S ⟨i, hi⟩ ≠ i then
    Nat.find h + 1 else (partitionToComp lam).length
/-- Literal un-repaired symmetric map fixing pairs when `literalStep1RowSym` hits the length. -/
noncomputable def chiLiteral {n : ℕ} (lam mu : n.Partition) (x : PairCarrierSym lam mu) :
    PairCarrierSym lam mu := by
  classical exact if x ∈ pairSetKKInvSym lam mu then
    if literalStep1RowSym x.1 = (partitionToComp lam).length then x else chi lam mu x else x
private lemma sort_of_pairwise_ge {l : List ℕ} (h : l.Pairwise (· ≥ ·)) :
    Multiset.sort (↑l : Multiset ℕ) (· ≥ ·) = l := by
  rw [Multiset.coe_sort]
  exact (List.mergeSort_perm l _).eq_of_pairwise' (List.pairwise_mergeSort' _ l) h
/-- **Counterexample for the sentinel erratum** at $n = 2$, $\lambda = (2)$, $\mu = (1, 1)$. -/
theorem chiLiteral_erratum_example :
    let lam : Nat.Partition 2 := Nat.Partition.indiscrete 2
    let mu : Nat.Partition 2 := TauCeti.Nat.Partition.ones 2
    have _hlen_mu : (partitionToComp mu).length = 2 := by
      rw [length_partitionToComp, TauCeti.Nat.Partition.ones_parts]; decide
    let S : BoundedSSYT (partitionToComp mu).length (ofPartition lam) :=
      ⟨(highestWeight (ofPartition lam)).benderKnuth 0, fun r c hc ↦ by
        have hr : r < 1 := by
          have hlt := lt_colLen_zero_of_mem hc
          rw [colLen_zero_ofPartition, Nat.Partition.indiscrete_parts (by decide : 2 ≠ 0)] at hlt
          change r < ({2} : Multiset ℕ).card at hlt; simpa using hlt
        rcases benderKnuth_apply_eq_or (highestWeight (ofPartition lam)) 0 r c with he | he | he
          <;> rw [he] <;> [rw [highestWeight_apply, ite_eq_left hc]; skip; skip] <;> omega⟩
    let T : THC (partitionToComp mu) := permToTHC _ (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩)
    (S, T) ∈ pairSetKKInvSym lam mu ∧ lam ≠ mu ∧
      literalStep1RowSym S = (partitionToComp lam).length ∧ chiLiteral lam mu (S, T) = (S, T) ∧
      (T.sgn : ℤ) = -1 ∧ (T.sgn : ℤ) ≠ 1 ∧ (chi lam mu (S, T)).2.sgn = -T.sgn := by
  intro lam mu hlen_mu S T
  have hlen_lam : (partitionToComp lam).length = 1 := by
    rw [length_partitionToComp, Nat.Partition.indiscrete_parts (by decide : 2 ≠ 0)]; decide
  have hlam_sort : lam.parts.sort (· ≥ ·) = [2] := Nat.Partition.indiscrete_parts (n := 2)
    (by decide) ▸ sort_of_pairwise_ge (l := [2]) (by decide)
  have hmu_sort : mu.parts.sort (· ≥ ·) = [1, 1] :=
    TauCeti.Nat.Partition.ones_parts 2 ▸ sort_of_pairwise_ge (l := [1, 1]) (by decide)
  have hp (j : Fin (partitionToComp mu).length) : ((partitionToComp mu)[j]).val = 1 := by
    change ((partitionToComp mu)[j.1]).val = 1
    rw [partitionToComp_getElem_eq_rowLen mu j.1 j.2, rowLen_ofPartition, hmu_sort]
    rcases j with ⟨m, hm⟩; rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl <;> rfl
  have hmem : (S, T) ∈ pairSetKKInvSym lam mu := mem_pairSetKKInvSym_iff_content.mpr fun ⟨k, hk⟩ ↦
    by change (((highestWeight (ofPartition lam)).benderKnuth 0).content k : ℤ) =
        deltaInvContent T ⟨k, hk⟩
       rw [content_benderKnuth, content_highestWeight, rowLen_ofPartition, hlam_sort,
         deltaInvContent_eq, hp, show T.perm.symm = Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ from by
           dsimp [T]; rw [perm_permToTHC, Equiv.symm_swap]]
       rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;>
         [rw [Equiv.swap_apply_left, Equiv.swap_apply_left];
          rw [Equiv.swap_apply_right, Equiv.swap_apply_right]] <;> rfl
  have hne : lam ≠ mu := fun e ↦ by
    have := congrArg (fun p : Nat.Partition 2 ↦ (partitionToComp p).length) e; omega
  have hv : rowMaxSym S ⟨0, by omega⟩ ≠ 0 := fun h0 ↦ hne ((forall_rowMaxSym_eq_iff hmem).mp
    fun ⟨r, hr⟩ ↦ by rcases (show r = 0 by omega) with rfl; exact h0)
  have hstep : literalStep1RowSym S = (partitionToComp lam).length := by
    rw [literalStep1RowSym, dite_eq_left ⟨0, by omega, hv⟩,
      Nat.le_zero.mp (Nat.find_min' _ ⟨by omega, hv⟩), hlen_lam]
  have hsgn : T.sgn = -1 := by
    rw [sgn_eq]; dsimp [T]
    rw [perm_permToTHC, Equiv.Perm.sign_swap (by intro e; injection e; omega)]
  exact ⟨hmem, hne, hstep, by rw [chiLiteral, ite_eq_left hmem, ite_eq_left hstep],
    by simp [hsgn], by simp [hsgn], chi_sgn hmem hne⟩
/-- Entry function of the concrete example tableau `S` of shape $(6, 5, 5, 4)$. -/
def figKKInvSymEntry (i j : ℕ) : ℕ :=
  ([[0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1], [3, 3, 3, 3, 4], [4, 4, 5, 5]].getD i []).getD j 0
/-- Partition $\lambda = (6, 5, 5, 4) \vdash 20$ for the concrete involution example. -/
def figLamSym : Nat.Partition 20 := ⟨↑([6, 5, 5, 4] : List ℕ), by simp, by decide⟩
/-- Partition $\mu = (6, 5, 3, 2, 2, 2) \vdash 20$ for the concrete involution example. -/
def figMuSym : Nat.Partition 20 := ⟨↑([6, 5, 3, 2, 2, 2] : List ℕ), by simp, by decide⟩
private lemma figLamSym_rowLen (i : ℕ) :
    (ofPartition figLamSym).rowLen i = ([6, 5, 5, 4] : List ℕ).getD i 0 :=
  (rowLen_ofPartition _ _).trans
    (congrArg (List.getD · i 0) (sort_of_pairwise_ge (l := [6, 5, 5, 4]) (by decide)))
theorem figMuSym_length : (partitionToComp figMuSym).length = 6 := by
  rw [length_partitionToComp]; decide
/-- Bounded semistandard Young tableau `S` for the concrete involution example. -/
def figKKInvSymTab : BoundedSSYT (partitionToComp figMuSym).length (ofPartition figLamSym) :=
  let L : List ℕ := [6, 5, 5, 4]
  let rows : List (List ℕ) := [[0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1], [3, 3, 3, 3, 4], [4, 4, 5, 5]]
  have hbd : ∀ i j, (i, j) ∈ ofPartition figLamSym → i < 4 ∧ j < L.getD i 0 ∧ j < 6 := fun i j h ↦
    by have hm := (figLamSym_rowLen i) ▸ mem_iff_lt_rowLen.mp h
       have hi : i < 4 := by_contra fun hg ↦ by
         rw [List.getD_eq_default _ _ (show L.length ≤ i by simp [L]; omega)] at hm; omega
       exact ⟨hi, hm, hm.trans_le ((by decide : ∀ a : Fin 4, L.getD a.1 0 ≤ 6) ⟨i, hi⟩)⟩
  ⟨{ entry := figKKInvSymEntry
     row_weak' := fun {i j₁ j₂} hj hc ↦ let ⟨hi, hm, hj₂⟩ := hbd i j₂ hc
       (by decide : ∀ a : Fin 4, ∀ b c : Fin 6, b < c → c.1 < L.getD a.1 0 →
         figKKInvSymEntry a.1 b.1 ≤ figKKInvSymEntry a.1 c.1)
         ⟨i, hi⟩ ⟨j₁, hj.trans hj₂⟩ ⟨j₂, hj₂⟩ hj hm
     col_strict' := fun {i₁ i₂ j} hi hc ↦ let ⟨hi₂, hm, hj⟩ := hbd i₂ j hc
       (by decide : ∀ a b : Fin 4, ∀ c : Fin 6, a < b → c.1 < L.getD b.1 0 →
         figKKInvSymEntry a.1 c.1 < figKKInvSymEntry b.1 c.1)
         ⟨i₁, hi.trans hi₂⟩ ⟨i₂, hi₂⟩ ⟨j, hj⟩ hi hm
     zeros' := fun {i j} hn ↦ if hi : i < 4 then List.getD_eq_default _ _ (((by decide :
         ∀ a : Fin 4, (rows.getD a.1 []).length = L.getD a.1 0) ⟨i, hi⟩) ▸
         Nat.le_of_not_lt ((figLamSym_rowLen i) ▸ mt mem_iff_lt_rowLen.mpr hn))
       else by rw [figKKInvSymEntry, List.getD_eq_default rows [] (Nat.le_of_not_lt hi)]; rfl },
   fun i j hc ↦ by
     rw [figMuSym_length]; let ⟨hi, hm, hj⟩ := hbd i j hc
     exact (by decide : ∀ a : Fin 4, ∀ b : Fin 6, b.1 < L.getD a.1 0 →
       figKKInvSymEntry a.1 b.1 < 6) ⟨i, hi⟩ ⟨j, hj⟩ hm⟩
/-- Concrete witness verifying the symmetric-function involution `chi` on $\lambda = (6, 5, 5, 4)$
and $\mu = (6, 5, 3, 2, 2, 2)$. -/
theorem figKKInvSymExample_spec :
    have _h6 : (partitionToComp figMuSym).length = 6 := figMuSym_length
    have _h4 : (partitionToComp figLamSym).length = 4 := by rw [length_partitionToComp]; decide
    let T : THC (partitionToComp figMuSym) :=
      permToTHC _ (Equiv.swap ⟨2, by omega⟩ ⟨3, by omega⟩ *
        Equiv.swap ⟨3, by omega⟩ ⟨4, by omega⟩)
    let res := chi figLamSym figMuSym (figKKInvSymTab, T)
    (figKKInvSymTab, T) ∈ pairSetKKInvSym figLamSym figMuSym ∧
      rowMaxSym figKKInvSymTab ⟨0, by omega⟩ = 0 ∧ rowMaxSym figKKInvSymTab ⟨1, by omega⟩ = 1 ∧
      rowMaxSym figKKInvSymTab ⟨2, by omega⟩ = 4 ∧
      (∀ i : Fin 6, (res.2.perm ⟨i.1, by omega⟩ : ℕ) = ![0, 1, 4, 3, 2, 5] i) ∧
      (∀ j : Fin 5, res.1.1 2 j.1 = ![3, 3, 4, 4, 4] j) ∧ res.2.sgn = -T.sgn ∧ res.2.sgn = -1 := by
  intro h6 h4 T res; let S0 := figKKInvSymTab; let L : List ℕ := [6, 5, 5, 4]
  let M6 : List ℕ := [6, 5, 3, 2, 2, 2]; have hmu_sort := sort_of_pairwise_ge (l := M6) (by decide)
  have hcol_lam : (ofPartition figLamSym).colLen 0 = 4 := by rw [colLen_zero_ofPartition]; decide
  have hS_cnt (k : Fin 6) : S0.1.content k.1 = ![6, 5, 0, 4, 3, 2] k := by
    have hrc (r : Fin 4) (x : ℕ) : S0.1.rowCountLt r.1 x =
        ((range (L.getD r.1 0)).filter fun j ↦ figKKInvSymEntry r.1 j < x).card := by
      rw [rowCountLt_eq_card_filter, figLamSym_rowLen]; rfl
    rw [content_eq_sum, hcol_lam, ← Fin.sum_univ_eq_sum_range (n := 4)
      (fun r ↦ S0.1.rowCountLt r (k.1 + 1) - S0.1.rowCountLt r k.1), Fin.sum_univ_four]
    simp only [hrc]; fin_cases k <;> decide
  have hTp_symm (k : Fin 6) : (T.perm.symm ⟨k.1, by omega⟩ : ℕ) = ![0, 1, 4, 2, 3, 5] k := by
    dsimp [T]; rw [perm_permToTHC, Equiv.Perm.mul_def, Equiv.symm_trans_apply,
      Equiv.symm_swap, Equiv.symm_swap]; fin_cases k <;> simp [Equiv.swap_apply_def]
  have hmem : (S0, T) ∈ pairSetKKInvSym figLamSym figMuSym := mem_pairSetKKInvSym_iff_content.mpr
    fun i ↦ by
      have hcnt : ∀ k : Fin 6, (S0.1.content k.1 : ℤ) = deltaInvContent T ⟨k.1, by omega⟩ := fun k ↦
        by rw [hS_cnt k, deltaInvContent_eq, show ((partitionToComp figMuSym)[T.perm.symm
               ⟨k.1, by omega⟩]).val = M6.getD (T.perm.symm ⟨k.1, by omega⟩).1 0 from by
             change ((partitionToComp figMuSym)[(T.perm.symm ⟨k.1, by omega⟩).1]).val = _
             rw [partitionToComp_getElem_eq_rowLen, rowLen_ofPartition]
             exact congrArg (List.getD · _ 0) hmu_sort, hTp_symm k]
           dsimp [M6]; fin_cases k <;> decide
      exact hcnt ⟨i.1, by omega⟩
  have hq0 : rowMaxSym S0 ⟨0, by omega⟩ = 0 := by rw [rowMaxSym_apply, figLamSym_rowLen]; decide
  have hq1 : rowMaxSym S0 ⟨1, by omega⟩ = 1 := by rw [rowMaxSym_apply, figLamSym_rowLen]; decide
  have hq2 : rowMaxSym S0 ⟨2, by omega⟩ = 4 := by rw [rowMaxSym_apply, figLamSym_rowLen]; decide
  have hviol : ∃ i, rowMaxSym S0 i ≠ i.1 := ⟨⟨2, by omega⟩, by rw [hq2]; decide⟩
  have hm : minViolatingRowSym S0 hviol = ⟨2, by omega⟩ := by
    have hs := minViolatingRowSym_spec S0 hviol
    rcases hp : minViolatingRowSym S0 hviol with ⟨r, hr⟩
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl | rfl | rfl | rfl
    · rw [hp, hq0] at hs; exact absurd rfl hs
    · rw [hp, hq1] at hs; exact absurd rfl hs
    · rfl
    · have := minViolatingRowSym_min _ hviol (i := ⟨2, by omega⟩)
        (by rw [hp]; exact Fin.mk_lt_mk.mpr (by decide))
      rw [hq2] at this; dsimp at this; omega
  have hsgnT : T.sgn = 1 := by
    rw [sgn_eq]; dsimp [T]; rw [perm_permToTHC, map_mul,
      Equiv.Perm.sign_swap (by intro e; injection e; omega),
      Equiv.Perm.sign_swap (by intro e; injection e; omega)]; rfl
  have hne : figLamSym ≠ figMuSym := fun e ↦ by
    have := congrArg (fun p ↦ (partitionToComp p).length) e; omega
  refine ⟨hmem, hq0, hq1, hq2, fun i ↦ ?_, fun j ↦ ?_,
    chi_sgn hmem hne, (chi_sgn hmem hne).trans (by rw [hsgnT])⟩
  · dsimp [res]; rw [chi_perm hmem hviol, show Equiv.swap
        (⟨rowMaxSym _ (minViolatingRowSym _ hviol) - 1, _⟩ : Fin _) ⟨_, _⟩ =
        Equiv.swap ⟨3, by omega⟩ ⟨4, by omega⟩ from by
      congr 1 <;> exact Fin.ext (by dsimp only; rw [hm, hq2])]
    dsimp [T]; rw [perm_permToTHC]; fin_cases i <;> simp [Equiv.swap_apply_def]
  · dsimp [res]; rw [chi_tab hmem hviol, hm, hq2, rowBenderKnuth_def]
    have hrc_in (r x : ℕ) : (replaceLeftmostSSYT S0 hviol).rowCountLt r x =
        ((range (L.getD r 0)).filter fun c ↦
          (if r = 2 ∧ c = S0.1.rowCountLt 2 4 then 3 else figKKInvSymEntry r c) < x).card := by
      rw [rowCountLt_eq_card_filter, figLamSym_rowLen]
      exact congrArg Finset.card
        (filter_congr fun c _ ↦ by rw [replaceLeftmostSSYT_apply, hm, hq2]; rfl)
    have hc24 : S0.1.rowCountLt 2 4 = 4 := by
      rw [rowCountLt_eq_card_filter, figLamSym_rowLen]; decide
    have hbk2 : bkSplit (replaceLeftmostSSYT S0 hviol) 3 2 = 2 := by
      dsimp [bkSplit, bkLower, bkUpper, bkPrev]; simp only [hrc_in, hc24]; decide
    have hin : (replaceLeftmostSSYT S0 hviol).InBlock 3 2 j.1 := by
      rw [inBlock_iff, hrc_in, hrc_in, hc24]; fin_cases j <;> decide
    rw [recut_apply_of_inBlock _ hin, hbk2]; fin_cases j <;> decide
end Witnesses
end Papers.arxiv_2511_18156
