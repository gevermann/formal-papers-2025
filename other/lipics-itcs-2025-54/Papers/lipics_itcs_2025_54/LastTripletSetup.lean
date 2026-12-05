module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludmila Glinskih and Artur Riazanov, "Partial
   Minimum Branching Program Size Problem Is ETH-Hard", lipics-itcs-2025-54, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2025.54. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2025_54.TripletStructure
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Block Alignment Setup and Exit Structure for Lemma 20

This module provides the auxiliary structural setup for Section 5.2 of `lipics-itcs-2025-54`:

* `exists_last_query_of_eval_true`: any accepting execution on a non-constant-true branching
  program passes through a last query node stepping directly into `.sink true`.
* `BlockSetup` and `exists_blockSetup`: aligns the `(y_j, z_j)` blocks of `B|_{x = 0^n}`
  (`lemma13_restrictX_false`) with the triplet ordering `D.blockOrder` from Lemma 12, proves that
  the entry node `uFirst s` never evaluates to constant `true` in `B|_{x = 1^n}`, and proves by
  strong induction on the triplet index that the `1`-edge out of `x_{κ(τ r')}` leads either
  directly to `.sink true` or to its own triplet's `z_{τ r'}`-node.
-/

namespace Papers.lipics_itcs_2025_54

open Cslib (BitString)
open Cslib.BranchingPrograms Cslib.Circuits

public section

section LastQueryNode

/-- If `P.nodes.eval w s = true` and `P.nodes.eval w_f s = false` for some `w_f`, then `w` visits
a last query node `u` reachable from `s` whose `w`-edge leads directly to `.sink true`. -/
theorem exists_last_query_of_eval_true {ι : Type*} {P : BranchingProgram ι Bool}
    {w : ι → Bool} {s : Fin P.size} (h1 : P.nodes.eval w s = true)
    (h0 : ∃ w_f, P.nodes.eval w_f s = false) :
    ∃ (u : Fin P.size) (var_u : ι) (next_u : Bool → Fin u.1),
      ReachesOn P.nodes w s u ∧
      nodesStepLt P.nodes u = .branch var_u next_u ∧
      nodesStepLt P.nodes ((next_u (w var_u)).castLE (Nat.le_of_lt u.isLt)) = .sink true := by
  induction hk : s.1 using Nat.strong_induction_on generalizing s with
  | ind k ih =>
    subst hk
    cases hst : nodesStepLt P.nodes s with
    | sink b =>
      exfalso
      obtain ⟨w_f, hw_f⟩ := h0
      rw [eval_eq_nodesStepLt, hst] at h1 hw_f
      rw [h1] at hw_f; cases hw_f
    | branch var next =>
      let c := (next (w var)).castLE (Nat.le_of_lt s.isLt)
      have hc1 : P.nodes.eval w c = true := by
        rw [eval_eq_nodesStepLt, hst] at h1; exact h1
      cases hsc : nodesStepLt P.nodes c with
      | sink b =>
        have hb : b = true := by
          rw [eval_eq_nodesStepLt, hsc] at hc1; exact hc1
        subst hb
        exact ⟨s, var, next, ReachesOn.refl s, hst, hsc⟩
      | branch var' next' =>
        have hex_below : ∀ (t : Fin P.size), t.1 ≤ c.1 → P.nodes.eval w t = true →
            (∃ var_t, QueriesAt P.nodes t var_t) →
            ∃ (u : Fin P.size) (var_u : ι) (next_u : Bool → Fin u.1),
              ReachesOn P.nodes w t u ∧
              nodesStepLt P.nodes u = .branch var_u next_u ∧
              nodesStepLt P.nodes ((next_u (w var_u)).castLE (Nat.le_of_lt u.isLt)) =
                .sink true := by
          intro t
          induction ht : t.1 using Nat.strong_induction_on generalizing t with
          | ind m ihm =>
            subst ht
            intro htc ht1 ⟨var_t, next_t, hstt⟩
            let d := (next_t (w var_t)).castLE (Nat.le_of_lt t.isLt)
            have hd1 : P.nodes.eval w d = true := by
              rw [eval_eq_nodesStepLt, hstt] at ht1; exact ht1
            cases hsd : nodesStepLt P.nodes d with
            | sink b =>
              have hb : b = true := by
                rw [eval_eq_nodesStepLt, hsd] at hd1; exact hd1
              subst hb
              exact ⟨t, var_t, next_t, ReachesOn.refl t, hstt, hsd⟩
            | branch var_d next_d =>
              have hd_lt : d.1 < t.1 := (next_t (w var_t)).isLt
              have hd_le : d.1 ≤ c.1 := hd_lt.le.trans htc
              obtain ⟨u, var_u, next_u, hru, hstu, hsu⟩ :=
                ihm d.1 hd_lt d rfl hd_le hd1 ⟨var_d, next_d, hsd⟩
              exact ⟨u, var_u, next_u, ReachesOn.step hstt hru, hstu, hsu⟩
        obtain ⟨u, var_u, next_u, hru, hstu, hsu⟩ := hex_below c le_rfl hc1 ⟨var', next', hsc⟩
        exact ⟨u, var_u, next_u, ReachesOn.step hst hru, hstu, hsu⟩

end LastQueryNode

section BlockSetup

variable {n : ℕ}

private theorem eq_of_strictMono_comp {f g : Equiv.Perm (Fin n)} {val : Fin n → ℕ}
    (hf : StrictMono (val ∘ f)) (hg : StrictMono (val ∘ g)) : f = g := by
  have hval_inj : Function.Injective val := by
    intro a b hab
    have h1 := hf.injective (show (val ∘ f) (f.symm a) = (val ∘ f) (f.symm b) by simpa using hab)
    simpa using congrArg f h1
  have haux : ∀ k : ℕ, (hk : k < n) → f ⟨k, hk⟩ = g ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      by_contra hne
      have hne_val : val (f ⟨k, hk⟩) ≠ val (g ⟨k, hk⟩) := fun h => hne (hval_inj h)
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · let m := g.symm (f ⟨k, hk⟩)
        have hgm : g m = f ⟨k, hk⟩ := Equiv.apply_symm_apply g _
        rcases lt_trichotomy m.1 k with hmk | hmk | hmk
        · have hprev := ih m.1 hmk m.isLt
          have hfm : f m = f ⟨k, hk⟩ := by simpa [Fin.eta] using hprev.trans hgm
          have := congrArg Fin.val (f.injective hfm); dsimp at this; omega
        · have hm_eq : m = ⟨k, hk⟩ := Fin.ext hmk
          exact hne (hm_eq ▸ hgm).symm
        · have := hg (show (⟨k, hk⟩ : Fin n) < m from hmk)
          dsimp [Function.comp] at this
          rw [hgm] at this; omega
      · let m := f.symm (g ⟨k, hk⟩)
        have hfm : f m = g ⟨k, hk⟩ := Equiv.apply_symm_apply f _
        rcases lt_trichotomy m.1 k with hmk | hmk | hmk
        · have hprev := ih m.1 hmk m.isLt
          have hgm : g m = g ⟨k, hk⟩ := by simpa [Fin.eta] using hprev.symm.trans hfm
          have := congrArg Fin.val (g.injective hgm); dsimp at this; omega
        · have hm_eq : m = ⟨k, hk⟩ := Fin.ext hmk
          exact hne (hm_eq ▸ hfm)
        · have := hf (show (⟨k, hk⟩ : Fin n) < m from hmk)
          dsimp [Function.comp] at this
          rw [hfm] at this; omega
  ext k; exact congrArg Fin.val (haux k.1 k.isLt)

theorem dagger_of_queriesAt {B : BranchingProgram (Fin (3 * n)) Bool}
    {hoa : IsOnceAppearance B} {hf : ComputesGammaPrime n B.eval}
    (D : TripletDecomposition hoa hf) (b : Fin n) {u : Fin B.size}
    (hq : QueriesAt B.nodes u (xIdx (D.kappa b)))
    (hxy : (posOf B hoa hf (xIdx (D.kappa b))).1 < (posOf B hoa hf (yIdx b)).1)
    (hxz : (posOf B hoa hf (xIdx (D.kappa b))).1 < (posOf B hoa hf (zIdx b)).1)
    (next_u : Bool → Fin u.1) (hst : nodesStepLt B.nodes u = .branch (xIdx (D.kappa b)) next_u) :
    ¬ (∀ w, B.nodes.eval w ((next_u true).castLE (Nat.le_of_lt u.isLt)) = true) := by
  have hu : u = qNode B hf (xIdx (D.kappa b)) := (qNode_eq_of_queriesAt hoa hf hq).symm
  subst hu
  exact D.dagger b hxy hxz next_u hst

/-- Helper: in an oaBP `B` computing `gammaPrime n`, the `x = 0^n` restriction evaluates to `false`
on `(0^n, 0^n, 1^n)` at the restricted target of every `x`-query node. -/
theorem B0_eval_xNode_false {B : BranchingProgram (Fin (3 * n)) Bool}
    (hoa : IsOnceAppearance B) (hf : ComputesGammaPrime n B.eval) (a : Fin n) :
    (restrictBP B (fixX n false)).nodes.eval (packXYZ' zerosVec zerosVec onesVec)
      ((restrictNodes (fixX n false) B.nodes).2 (qNode B hf (xIdx a))) = false := by
  let Bz1 := restrictBP B (fixZ n true)
  let s : BitString (3 * n) := packXYZ' zerosVec zerosVec onesVec
  have h14_3 := lemma14_restrictZ_true hoa hf
  have hq_z1 : QueriesAt Bz1.nodes (qNode B hf (xIdx a)) (xIdx a) :=
    (queriesAt_restrictNodes_iff (fixZ n true) B.nodes _ _).mpr
      ⟨queriesAt_qNode hf (xIdx a), by simp⟩
  have hr_zeros : ReachesOn Bz1.nodes (fun _ => false) Bz1.start (qNode B hf (xIdx a)) :=
    h14_3.1 (qNode B hf (xIdx a)) ⟨xIdx a, hq_z1⟩
  have hr_s_z1 : ReachesOn Bz1.nodes s Bz1.start (qNode B hf (xIdx a)) := by
    refine reachesOn_of_eq_on_sub hr_zeros fun u var hqu _ _ => ?_
    have hfix := (queriesAt_restrictNodes (fixZ n true) B.nodes u var hqu).2
    rcases eq_xIdx_or_yIdx_or_zIdx var with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · simp [s]
    · simp [s]
    · simp at hfix
  have hcons_z1 : ∀ var bv, fixZ n true var = some bv → s var = bv := by
    intro var bv hv
    rcases eq_xIdx_or_yIdx_or_zIdx var with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · simp at hv
    · simp at hv
    · simp only [fixZ_zIdx, Option.some.injEq] at hv; subst hv; simp [s]
  have hr_s : ReachesOn B.nodes s B.start (qNode B hf (xIdx a)) :=
    reachesOn_of_reachesOn_restrictNodes (fixZ n true) B.nodes hcons_z1 hr_s_z1
  have hcons_x0 : ∀ var bv, fixX n false var = some bv → s var = bv := by
    intro var bv hv
    rcases eq_xIdx_or_yIdx_or_zIdx var with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · simp only [fixX_xIdx, Option.some.injEq] at hv; subst hv; simp [s]
    · simp at hv
    · simp at hv
  change (restrictNodes (fixX n false) B.nodes).1.eval s
    ((restrictNodes (fixX n false) B.nodes).2 (qNode B hf (xIdx a))) = false
  rw [eval_restrictNodes_tgt (fixX n false) B.nodes hcons_x0, ← reachesOn_eval hr_s]
  exact hf s false (by simp [s])

/-- Helper: in `B`, along a path `ReachesOn B.nodes w B.start v` ending at a node `v` in triplet
`r`, either `B.start` is already in triplet `r` or there is a last node `u'` in an earlier triplet
`r' < r` stepping directly to a node `v₀` in triplet `r` with `ReachesOn B.nodes w v₀ v`. -/
theorem exists_triplet_entry {B : BranchingProgram (Fin (3 * n)) Bool}
    (hoa : IsOnceAppearance B) (hf : ComputesGammaPrime n B.eval)
    (_D : TripletDecomposition hoa hf) {w : BitString (3 * n)} {r : Fin n} {v : Fin B.size}
    (hv_in : ∃ var_v, QueriesAt B.nodes v var_v ∧ (posOf B hoa hf var_v).1 / 3 = r.1)
    (hr : ReachesOn B.nodes w B.start v) :
    (∃ var_s, QueriesAt B.nodes B.start var_s ∧ (posOf B hoa hf var_s).1 / 3 = r.1 ∧
      ReachesOn B.nodes w B.start v) ∨
    (∃ (r' : Fin n) (u' v₀ : Fin B.size) (var_u' var_v0 : Fin (3 * n))
        (next_u' : Bool → Fin u'.1),
      r'.1 < r.1 ∧
      ReachesOn B.nodes w B.start u' ∧
      nodesStepLt B.nodes u' = .branch var_u' next_u' ∧
      (posOf B hoa hf var_u').1 / 3 = r'.1 ∧
      (next_u' (w var_u')).castLE (Nat.le_of_lt u'.isLt) = v₀ ∧
      QueriesAt B.nodes v₀ var_v0 ∧
      (posOf B hoa hf var_v0).1 / 3 = r.1 ∧
      ReachesOn B.nodes w v₀ v) := by
  suffices hgen : ∀ (s : Fin B.size), ReachesOn B.nodes w s v →
      (∃ var_s, QueriesAt B.nodes s var_s ∧ (posOf B hoa hf var_s).1 / 3 = r.1 ∧
        ReachesOn B.nodes w s v) ∨
      (∃ (r' : Fin n) (u' v₀ : Fin B.size) (var_u' var_v0 : Fin (3 * n))
          (next_u' : Bool → Fin u'.1),
        r'.1 < r.1 ∧
        ReachesOn B.nodes w s u' ∧
        nodesStepLt B.nodes u' = .branch var_u' next_u' ∧
        (posOf B hoa hf var_u').1 / 3 = r'.1 ∧
        (next_u' (w var_u')).castLE (Nat.le_of_lt u'.isLt) = v₀ ∧
        QueriesAt B.nodes v₀ var_v0 ∧
        (posOf B hoa hf var_v0).1 / 3 = r.1 ∧
        ReachesOn B.nodes w v₀ v) from hgen B.start hr
  clear hr
  intro s hrs
  induction hrs with
  | refl _ =>
    obtain ⟨var_v, hqv, hdiv⟩ := hv_in
    exact .inl ⟨var_v, hqv, hdiv, ReachesOn.refl _⟩
  | @step u t var_u next_u hst hnext ih =>
    have hdiv_u_lt : (posOf B hoa hf var_u).1 / 3 < n := by
      have := (posOf B hoa hf var_u).isLt; omega
    have hq_u : qNode B hf var_u = u := qNode_eq_of_queriesAt hoa hf ⟨next_u, hst⟩
    rcases ih hv_in with
        ⟨var_c, hqc, hdiv_c, hrc⟩ |
        ⟨r', u', v₀, var_u', var_v0, next_u', hlt', hru', hstu', hdiv', hstep', hqv0, hdiv0, hrv0⟩
    · have hp_uc : (posOf B hoa hf var_u).1 < (posOf B hoa hf var_c).1 := by
        have hq_c : qNode B hf var_c = (next_u (w var_u)).castLE (Nat.le_of_lt u.isLt) :=
          qNode_eq_of_queriesAt hoa hf hqc
        have hlt_u_c : (qNode B hf var_c).1 < u.1 := by rw [hq_c]; exact (next_u (w var_u)).isLt
        exact (posOf_lt_iff hoa hf var_u var_c).mpr (by rw [hq_u]; exact hlt_u_c)
      have hdiv_le : (posOf B hoa hf var_u).1 / 3 ≤ r.1 := by omega
      rcases eq_or_lt_of_le hdiv_le with hEq | hlt
      · exact .inl ⟨var_u, ⟨next_u, hst⟩, hEq, ReachesOn.step hst hnext⟩
      · exact .inr ⟨⟨(posOf B hoa hf var_u).1 / 3, hdiv_u_lt⟩, u,
          (next_u (w var_u)).castLE (Nat.le_of_lt u.isLt), var_u, var_c, next_u,
          hlt, ReachesOn.refl u, hst, rfl, rfl, hqc, hdiv_c, hrc⟩
    · exact .inr ⟨r', u', v₀, var_u', var_v0, next_u', hlt', ReachesOn.step hst hru',
        hstu', hdiv', hstep', hqv0, hdiv0, hrv0⟩

private theorem nodesStepLt_branch_congr {ι α : Type*} {m : ℕ}
    {Q : BranchingProgram.Nodes ι α m} {u v : Fin m} {var : ι} {next : α → Fin u.1}
    (huv : u = v) (hst : nodesStepLt Q u = .branch var next) :
    ∃ next' : α → Fin v.1,
      nodesStepLt Q v = .branch var next' ∧
      ∀ a, (next' a).castLE (Nat.le_of_lt v.isLt) =
        (next a).castLE (Nat.le_of_lt u.isLt) := by
  subst huv; exact ⟨next, hst, fun _ => rfl⟩

/-- Structural alignment between the `(y_j, z_j)` blocks of `B|_{x = 0^n}` and the triplet
ordering `D.blockOrder`, together with the `x = 1`-exit invariant needed by Lemma 20. -/
structure TripletBlockSetup {B : BranchingProgram (Fin (3 * n)) Bool}
    (hoa : IsOnceAppearance B) (hf : ComputesGammaPrime n B.eval)
    (D : TripletDecomposition hoa hf) where
  /-- First (larger `Fin B.size`) query node `{y_{τ s}, z_{τ s}}` in block `s`. -/
  uFirst : Fin n → Fin B.size
  /-- Second (smaller `Fin B.size`) query node `{y_{τ s}, z_{τ s}}` in block `s`. -/
  uSecond : Fin n → Fin B.size
  start_eq : ∀ (hn : 0 < n), (restrictBP B (fixX n false)).start = uFirst ⟨0, hn⟩
  spec : ∀ s : Fin n,
    IsYZBlock (restrictBP B (fixX n false)) (D.blockOrder s) (uFirst s) (uSecond s)
      (if h2 : s.1 + 1 < n then some (uFirst ⟨s.1 + 1, h2⟩) else none)
  pair : ∀ s : Fin n,
    (uFirst s = qNode B hf (yIdx (D.blockOrder s)) ∧
      uSecond s = qNode B hf (zIdx (D.blockOrder s))) ∨
    (uFirst s = qNode B hf (zIdx (D.blockOrder s)) ∧
      uSecond s = qNode B hf (yIdx (D.blockOrder s)))
  mono : ∀ s₁ s₂ : Fin n, s₁.1 ≤ s₂.1 → (uFirst s₂).1 ≤ (uFirst s₁).1
  next_lt : ∀ s : Fin n, (hs : s.1 + 1 < n) → (uFirst ⟨s.1 + 1, hs⟩).1 < (uSecond s).1
  hr_zeros_uFirst : ∀ s : Fin n,
    ReachesOn (restrictBP B (fixX n false)).nodes zerosVec
      (restrictBP B (fixX n false)).start (uFirst s)
  eval_B0_zeros : (restrictBP B (fixX n false)).eval zerosVec = false
  var_of_div : ∀ (s : Fin n) (var : Fin (3 * n)),
    (posOf B hoa hf var).1 / 3 = s.1 →
    var = xIdx (D.kappa (D.blockOrder s)) ∨
    var = yIdx (D.blockOrder s) ∨
    var = zIdx (D.blockOrder s)
  uFirst_not_const_B1 : ∀ s : Fin n,
    ¬ (∀ w', (restrictBP B (fixX n true)).nodes.eval w' (uFirst s) = true)
  x_one_own_or_sink : ∀ (r' : Fin n) (next_x : Bool → Fin (qNode B hf
      (xIdx (D.kappa (D.blockOrder r')))).1),
    nodesStepLt B.nodes (qNode B hf (xIdx (D.kappa (D.blockOrder r')))) =
      .branch (xIdx (D.kappa (D.blockOrder r'))) next_x →
    let c1 := (next_x true).castLE (Nat.le_of_lt
      (qNode B hf (xIdx (D.kappa (D.blockOrder r')))).isLt)
    nodesStepLt B.nodes c1 = .sink true ∨ c1 = qNode B hf (zIdx (D.blockOrder r'))

theorem exists_tripletBlockSetup {B : BranchingProgram (Fin (3 * n)) Bool}
    (hoa : IsOnceAppearance B) (hf : ComputesGammaPrime n B.eval)
    (D : TripletDecomposition hoa hf) :
    Nonempty (TripletBlockSetup hoa hf D) := by
  classical
  let B0 := restrictBP B (fixX n false)
  let B1 := restrictBP B (fixX n true)
  let Bz1 := restrictBP B (fixZ n true)
  obtain ⟨blocks, hnodup, hmem, hlen, hblocks⟩ := lemma13_restrictX_false hoa hf
  have h14_2 := lemma14_restrictX_true hoa hf
  have h14_3 := lemma14_restrictZ_true hoa hf
  have hspec : ∀ s (hs : s < blocks.length),
      let cur := blocks[s]
      let tail? := if h2 : s + 1 < blocks.length then some blocks[s + 1].2.1 else none
      IsYZBlock B0 cur.1 cur.2.1 cur.2.2 tail? := by
    rcases blocks with _ | ⟨hd, tl⟩
    · intro s hs; simp at hs
    · intro s hs; exact hblocks.2 s hs
  have hstart0 : ∀ (hpos : 0 < blocks.length), B0.start = blocks[0].2.1 := by
    rcases blocks with _ | ⟨hd, tl⟩
    · intro hpos; simp at hpos
    · intro _; exact hblocks.1.symm
  have ⟨hpair, hlt_blk, _, _, _⟩ := blocks_no_yz_between hoa hf hnodup hmem hspec
  let τB_fun : Fin n → Fin n := fun s => (blocks[s.1]'(by omega)).1
  have hτB_inj : Function.Injective τB_fun := by
    intro s₁ s₂ hEq
    have hnd := List.nodup_iff_injective_getElem.mp hnodup
    have h1 : s₁.1 < (blocks.map Prod.fst).length := by simp [hlen]
    have h2 : s₂.1 < (blocks.map Prod.fst).length := by simp [hlen]
    have hget : (blocks.map Prod.fst)[s₁.1]'h1 = (blocks.map Prod.fst)[s₂.1]'h2 := by
      simpa [τB_fun] using hEq
    exact Fin.ext (by
      have := congrArg Fin.val (@hnd ⟨s₁.1, h1⟩ ⟨s₂.1, h2⟩ hget)
      dsimp at this; exact this)
  let τB : Equiv.Perm (Fin n) := Equiv.ofBijective τB_fun
    ⟨hτB_inj, Finite.injective_iff_surjective.mp hτB_inj⟩
  have hτ_eq : τB = D.blockOrder := by
    refine eq_of_strictMono_comp (val := fun k => (posOf B hoa hf (yIdx k)).1) ?_ ?_
    · intro s₁ s₂ hlt
      dsimp [Function.comp, τB, τB_fun]
      have hs1 : s₁.1 < blocks.length := by omega
      have hs2 : s₂.1 < blocks.length := by omega
      have hba1 : blocks[s₁.1].2.2.1 < blocks[s₁.1].2.1.1 := (hspec s₁.1 hs1).1
      have hba2 : blocks[s₂.1].2.2.1 < blocks[s₂.1].2.1.1 := (hspec s₂.1 hs2).1
      have hp1 := hpair s₁.1 hs1; dsimp only at hp1
      have hp2 := hpair s₂.1 hs2; dsimp only at hp2
      have hq_lt : blocks[s₂.1].2.1.1 < blocks[s₁.1].2.2.1 := by
        simpa using hlt_blk s₁.1 s₂.1 hs1 hs2 hlt
      have hy1_ge : blocks[s₁.1].2.2.1 ≤ (qNode B hf (yIdx blocks[s₁.1].1)).1 := by
        rcases hp1 with ⟨h1, _⟩ | ⟨_, h2⟩
        · have h1v := congrArg Fin.val h1; rw [← h1v]; exact hba1.le
        · have h2v := congrArg Fin.val h2; exact le_of_eq h2v
      have hy2_le : (qNode B hf (yIdx blocks[s₂.1].1)).1 ≤ blocks[s₂.1].2.1.1 := by
        rcases hp2 with ⟨h1, _⟩ | ⟨_, h2⟩
        · have h1v := congrArg Fin.val h1; exact le_of_eq h1v.symm
        · have h2v := congrArg Fin.val h2; rw [← h2v]; exact hba2.le
      exact (posOf_lt_iff hoa hf _ _).mpr (hy2_le.trans_lt (hq_lt.trans_le hy1_ge))
    · intro s₁ s₂ hlt
      dsimp [Function.comp]
      have h1 := (D.pos_div_three s₁).2.1
      have h2 := (D.pos_div_three s₂).2.1
      have : s₁.1 < s₂.1 := hlt
      omega
  have hblk_id : ∀ s : Fin n, (blocks[s.1]'(by omega)).1 = D.blockOrder s := fun s =>
    congrArg (fun (e : Equiv.Perm (Fin n)) => e s) hτ_eq
  let uFirst (s : Fin n) : Fin B.size := (blocks[s.1]'(by omega)).2.1
  let uSecond (s : Fin n) : Fin B.size := (blocks[s.1]'(by omega)).2.2
  have hstart0' : ∀ (hn : 0 < n), B0.start = uFirst ⟨0, hn⟩ := by
    intro hn; exact hstart0 (by omega)
  have hblk_spec : ∀ s : Fin n,
      IsYZBlock B0 (D.blockOrder s) (uFirst s) (uSecond s)
        (if h2 : s.1 + 1 < n then some (uFirst ⟨s.1 + 1, h2⟩) else none) := by
    intro s
    have hs : s.1 < blocks.length := by omega
    have h := hspec s.1 hs
    dsimp only at h
    rw [hblk_id s] at h
    by_cases h2 : s.1 + 1 < n
    · have h2' : s.1 + 1 < blocks.length := by omega
      simp only [h2, h2', ↓reduceDIte] at h ⊢
      exact h
    · have h2' : ¬ (s.1 + 1 < blocks.length) := by omega
      simp only [h2, h2', ↓reduceDIte] at h ⊢
      exact h
  have hblk_pair : ∀ s : Fin n,
      (uFirst s = qNode B hf (yIdx (D.blockOrder s)) ∧
        uSecond s = qNode B hf (zIdx (D.blockOrder s))) ∨
      (uFirst s = qNode B hf (zIdx (D.blockOrder s)) ∧
        uSecond s = qNode B hf (yIdx (D.blockOrder s))) := by
    intro s
    have h := hpair s.1 (by omega)
    dsimp only at h
    rwa [hblk_id s] at h
  have hnext_lt : ∀ s : Fin n, (hs : s.1 + 1 < n) → (uFirst ⟨s.1 + 1, hs⟩).1 < (uSecond s).1 := by
    intro s hs
    exact hlt_blk s.1 (s.1 + 1) (by omega) (by omega) (Nat.lt_succ_self _)
  have hblk_mono : ∀ s₁ s₂ : Fin n, s₁.1 ≤ s₂.1 → (uFirst s₂).1 ≤ (uFirst s₁).1 := by
    intro s₁ s₂ hle
    rcases eq_or_lt_of_le hle with hEq | hlt
    · have : s₁ = s₂ := Fin.ext hEq; rw [this]
    · have h1 := hlt_blk s₁.1 s₂.1 (by omega) (by omega) hlt
      have hba : (uSecond s₁).1 < (uFirst s₁).1 := (hblk_spec s₁).1
      have h1' : (uFirst s₂).1 < (uSecond s₁).1 := h1
      omega
  have hr_zeros_uFirst : ∀ s : Fin n, ReachesOn B0.nodes zerosVec B0.start (uFirst s) := by
    intro s
    induction hs_idx : s.1 generalizing s with
    | zero =>
      have hs0 : s = ⟨0, by omega⟩ := Fin.ext hs_idx
      rw [hs0]; change ReachesOn B0.nodes zerosVec B0.start (blocks[0]'(by omega)).2.1
      rw [hstart0 (by omega)]; exact ReachesOn.refl _
    | succ t iht =>
      have ht' : t < n := by omega
      have hpre := iht ⟨t, ht'⟩ rfl
      have hsp_t := hblk_spec ⟨t, ht'⟩
      have ht1 : t + 1 < n := by omega
      simp only [ht1, ↓reduceDIte] at hsp_t
      obtain ⟨varA, nextA, hstA, _, hA0⟩ := hsp_t.2.2.1
      refine reachesOn_trans hpre (ReachesOn.step hstA ?_)
      have hzA : (zerosVec : BitString (3 * n)) varA = false := rfl
      rw [hzA]
      have hs_eq : s = ⟨t + 1, ht1⟩ := Fin.ext hs_idx
      rw [hs_eq]
      dsimp only at hA0
      rw [hA0.2]; exact ReachesOn.refl _
  have h0_B0 : B0.eval zerosVec = false := by
    dsimp [B0]
    rw [eval_restrictX B false zerosVec]
    have hz : packXYZ' (fun _ => false) (unpackY' zerosVec) (unpackZ' zerosVec) =
        (zerosVec : BitString (3 * n)) := by
      funext v
      rcases eq_xIdx_or_yIdx_or_zIdx v with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
    have h1 := gammaPrime_clause1 (n := n) zerosVec zerosVec
    have hz0 : packXYZ' (zerosVec : BitString n) zerosVec zerosVec =
        (zerosVec : BitString (3 * n)) := by
      funext v
      rcases eq_xIdx_or_yIdx_or_zIdx v with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
    rw [hz0] at h1
    simp only [zerosVec_apply, Bool.false_eq_true, and_self] at h1
    rw [show decide (∃ _ : Fin n, False) = false from decide_eq_false (by simp)] at h1
    rw [hz]
    exact hf zerosVec false h1
  have hvar_of_div : ∀ (s : Fin n) (var : Fin (3 * n)),
      (posOf B hoa hf var).1 / 3 = s.1 →
      var = xIdx (D.kappa (D.blockOrder s)) ∨
      var = yIdx (D.blockOrder s) ∨
      var = zIdx (D.blockOrder s) := by
    intro s var hdiv
    have hmem_t : var ∈ ({ topLabel B hoa hf ⟨3 * s.1, by omega⟩,
        topLabel B hoa hf ⟨3 * s.1 + 1, by omega⟩,
        topLabel B hoa hf ⟨3 * s.1 + 2, by omega⟩ } : Finset (Fin (3 * n))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have hrem : (posOf B hoa hf var).1 = 3 * s.1 ∨
          (posOf B hoa hf var).1 = 3 * s.1 + 1 ∨
          (posOf B hoa hf var).1 = 3 * s.1 + 2 := by omega
      rcases hrem with h | h | h
      · left; have hp : posOf B hoa hf var = ⟨3 * s.1, by omega⟩ := Fin.ext h
        rw [← hp]; exact (Equiv.apply_symm_apply _ _).symm
      · right; left; have hp : posOf B hoa hf var = ⟨3 * s.1 + 1, by omega⟩ := Fin.ext h
        rw [← hp]; exact (Equiv.apply_symm_apply _ _).symm
      · right; right; have hp : posOf B hoa hf var = ⟨3 * s.1 + 2, by omega⟩ := Fin.ext h
        rw [← hp]; exact (Equiv.apply_symm_apply _ _).symm
    rw [D.triplet_eq s] at hmem_t
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem_t
  have huFirst_not_const_B1 : ∀ s : Fin n, ¬ (∀ w', B1.nodes.eval w' (uFirst s) = true) := by
    intro s hconst
    let k := D.blockOrder s
    rcases hblk_pair s with ⟨huf, hus⟩ | ⟨huf, _⟩
    · obtain ⟨next_yk, hst_yk⟩ := queriesAt_qNode hf (yIdx k)
      let cy1 := (next_yk true).castLE (Nat.le_of_lt (qNode B hf (yIdx k)).isLt)
      let cy0 := (next_yk false).castLE (Nat.le_of_lt (qNode B hf (yIdx k)).isLt)
      obtain ⟨_, nextA, hstA, hA1, _⟩ := (hblk_spec s).2.2.1
      obtain ⟨nextA', hstA', hnextA'⟩ := nodesStepLt_branch_congr huf hstA
      obtain ⟨_, hbr0⟩ := restrictNodes_branch_next (fixX n false) B.nodes hst_yk hstA'
      have htgt_cy1 : (restrictNodes (fixX n false) B.nodes).2 cy1 = qNode B hf (zIdx k) := by
        rw [← hbr0 true, hnextA' true]
        have hEq := congrArg Fin.val hA1
        exact Fin.ext (by simpa [hus] using hEq)
      by_cases hcy1 : cy1 = qNode B hf (zIdx k)
      · have hq_yk_B1 : QueriesAt B1.nodes (qNode B hf (yIdx k)) (yIdx k) :=
          (queriesAt_restrictNodes_iff (fixX n true) B.nodes _ _).mpr
            ⟨queriesAt_qNode hf (yIdx k), by simp⟩
        obtain ⟨next_yk1, hst_yk1⟩ := hq_yk_B1
        obtain ⟨_, hbr1⟩ := restrictNodes_branch_next (fixX n true) B.nodes hst_yk hst_yk1
        have h1_B1 : (next_yk1 true).castLE (Nat.le_of_lt (qNode B hf (yIdx k)).isLt) =
            qNode B hf (zIdx k) := by
          rw [hbr1 true]; change (restrictNodes (fixX n true) B.nodes).2 cy1 = _
          rw [hcy1]
          exact restrictNodes_tgt_eq_self_of_queriesAt (fixX n true) B.nodes
            (queriesAt_qNode hf (zIdx k)) (by simp)
        obtain ⟨uzk, hq_uzk, _, huzk_ev⟩ := h14_2.2.2.1 k
        have hEq_zk : qNode B hf (zIdx k) = uzk :=
          isOnceAppearance_restrictBP B (fixX n true) hoa _ _ (zIdx k)
            ((queriesAt_restrictNodes_iff (fixX n true) B.nodes _ _).mpr
              ⟨queriesAt_qNode hf (zIdx k), by simp⟩) hq_uzk
        let w_test : BitString (3 * n) := packXYZ' onesVec onesVec zerosVec
        have ht : B1.nodes.eval w_test (qNode B hf (yIdx k)) = true := huf ▸ hconst w_test
        rw [eval_eq_nodesStepLt B1.nodes w_test (qNode B hf (yIdx k)), hst_yk1] at ht
        have hyk_t : w_test (yIdx k) = true := by simp [w_test]
        dsimp only at ht; rw [hyk_t] at ht
        have ht1 : B1.nodes.eval w_test uzk = true := (h1_B1.trans hEq_zk) ▸ ht
        rw [huzk_ev w_test] at ht1
        have hfl : decide (∃ t ∈ remZ B1 uzk, w_test (zIdx t) = true) = false :=
          decide_eq_false fun ⟨t, _, hzt⟩ => by simp [w_test] at hzt
        rw [hfl] at ht1; cases ht1
      · have hne' : (restrictNodes (fixX n false) B.nodes).2 cy1 ≠ cy1 := by
          rw [htgt_cy1]; exact Ne.symm hcy1
        obtain ⟨var_c, _, next_c, hqc, hfix_c⟩ := restrictNodes_tgt_ne_imp _ _ hne'
        obtain ⟨a, rfl⟩ : ∃ a : Fin n, var_c = xIdx a := by
          rcases eq_xIdx_or_yIdx_or_zIdx var_c with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩
          · exact ⟨a, rfl⟩
          · simp at hfix_c
          · simp at hfix_c
        have hq_c : qNode B hf (xIdx a) = cy1 := qNode_eq_of_queriesAt hoa hf ⟨next_c, hqc⟩
        have hle_zk : (qNode B hf (zIdx k)).1 ≤ cy1.1 := by
          rw [← htgt_cy1]; exact restrictNodes_tgt_le _ _ cy1
        have hlt_zk : (qNode B hf (zIdx k)).1 < (qNode B hf (xIdx a)).1 := by
          rw [hq_c]; exact Nat.lt_of_le_of_ne hle_zk (fun h => hcy1 (Fin.ext h.symm))
        have hlt_yk : (qNode B hf (xIdx a)).1 < (qNode B hf (yIdx k)).1 := by
          rw [hq_c]; exact (next_yk true).isLt
        have hp1 := (posOf_lt_iff hoa hf (yIdx k) (xIdx a)).mpr hlt_yk
        have hp2 := (posOf_lt_iff hoa hf (xIdx a) (zIdx k)).mpr hlt_zk
        have hd_y := (D.pos_div_three s).2.1
        have hd_z := (D.pos_div_three s).2.2
        have hp_succ1 : (posOf B hoa hf (yIdx k)).1 + 1 = (posOf B hoa hf (xIdx a)).1 := by
          change (posOf B hoa hf (yIdx k)).1 / 3 = s.1 at hd_y
          change (posOf B hoa hf (zIdx k)).1 / 3 = s.1 at hd_z
          omega
        have hq_yk_z1 : QueriesAt Bz1.nodes (qNode B hf (yIdx k)) (yIdx k) :=
          (queriesAt_restrictNodes_iff (fixZ n true) B.nodes _ _).mpr
            ⟨queriesAt_qNode hf (yIdx k), by simp⟩
        have hq_xa_z1 : QueriesAt Bz1.nodes cy1 (xIdx a) :=
          (queriesAt_restrictNodes_iff (fixZ n true) B.nodes _ _).mpr ⟨⟨next_c, hqc⟩, by simp⟩
        obtain ⟨next_yk_z1, hst_yk_z1⟩ := hq_yk_z1
        have h0_z1 : (next_yk_z1 false).castLE (Nat.le_of_lt (qNode B hf (yIdx k)).isLt) = cy1 := by
          refine h14_3.2.2.2.1 _ cy1 (yIdx k) next_yk_z1 hst_yk_z1 ⟨xIdx a, hq_xa_z1⟩
            (next_yk true).isLt ?_
          intro v ⟨var_v, hqv⟩ hlt_v
          have hqvB := (queriesAt_restrictNodes _ _ _ _ hqv).1
          have hqEq := qNode_eq_of_queriesAt hoa hf hqvB
          by_contra hgt; push Not at hgt
          exact ((posOf_succ_eq_iff hoa hf).mp hp_succ1).2 var_v
            ⟨by rw [hqEq, hq_c]; exact hgt, by rw [hqEq]; exact hlt_v⟩
        obtain ⟨_, hbr_z1⟩ := restrictNodes_branch_next (fixZ n true) B.nodes hst_yk hst_yk_z1
        have htgt_cy0 : (restrictNodes (fixZ n true) B.nodes).2 cy0 = cy1 := by
          rw [← hbr_z1 false]; exact h0_z1
        have hcy0_eq : cy0 = cy1 := by
          by_contra hne0
          have hne0' : (restrictNodes (fixZ n true) B.nodes).2 cy0 ≠ cy0 := by
            rw [htgt_cy0]; exact Ne.symm hne0
          obtain ⟨var_d, _, next_d, hqd, _⟩ := restrictNodes_tgt_ne_imp _ _ hne0'
          have hq_d := qNode_eq_of_queriesAt hoa hf ⟨next_d, hqd⟩
          have hle_d : cy1.1 ≤ cy0.1 := by rw [← htgt_cy0]; exact restrictNodes_tgt_le _ _ cy0
          exact ((posOf_succ_eq_iff hoa hf).mp hp_succ1).2 var_d
            ⟨by rw [hq_d, hq_c]; exact Nat.lt_of_le_of_ne hle_d (fun h => hne0 (Fin.ext h.symm)),
             by rw [hq_d]; exact (next_yk false).isLt⟩
        have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 => by subst h0; exact Fin.elim0 s
        obtain ⟨w0, w1, hdiff, hne_ev⟩ := gammaPrime_essentialAt hn_pos hf (yIdx k)
        apply hne_ev
        have hsame_all : ∀ (t : Fin B.size), B.nodes.eval w0 t = B.nodes.eval w1 t := by
          intro t
          induction ht : t.1 using Nat.strong_induction_on generalizing t with
          | ind m ihm =>
            subst ht
            rw [eval_eq_nodesStepLt B.nodes w0 t, eval_eq_nodesStepLt B.nodes w1 t]
            cases hst : nodesStepLt B.nodes t with
            | sink _ => rfl
            | branch var next =>
              by_cases hvy : var = yIdx k
              · subst hvy
                have ht_eq : t = qNode B hf (yIdx k) :=
                  (qNode_eq_of_queriesAt hoa hf ⟨next, hst⟩).symm
                subst ht_eq
                rw [hst_yk] at hst; cases hst
                have hnext_eq : next_yk (w0 (yIdx k)) = next_yk (w1 (yIdx k)) := by
                  have h01 : next_yk false = next_yk true :=
                    Fin.ext (by simpa [cy0, cy1] using congrArg Fin.val hcy0_eq)
                  cases w0 (yIdx k) <;> cases w1 (yIdx k) <;> simp [h01]
                dsimp only; rw [hnext_eq]
                exact ihm _ (next_yk (w1 (yIdx k))).isLt _ rfl
              · dsimp only; rw [hdiff var hvy]
                exact ihm _ (next (w1 var)).isLt _ rfl
        exact hsame_all B.start
    · obtain ⟨uzk, hq_uzk, _, huzk_ev⟩ := h14_2.2.2.1 k
      have hEq_zk : uFirst s = uzk := by
        rw [huf]
        exact isOnceAppearance_restrictBP B (fixX n true) hoa _ _ (zIdx k)
          ((queriesAt_restrictNodes_iff (fixX n true) B.nodes _ _).mpr
            ⟨queriesAt_qNode hf (zIdx k), by simp⟩) hq_uzk
      have ht := hconst zerosVec
      rw [hEq_zk, huzk_ev zerosVec] at ht
      have hfl : decide (∃ t ∈ remZ B1 uzk, (zerosVec : BitString (3 * n)) (zIdx t) = true) =
          false := decide_eq_false fun ⟨t, _, hzt⟩ => by simp at hzt
      rw [hfl] at ht; cases ht
  have hx_one_own_or_sink : ∀ (r' : Fin n) (next_x : Bool → Fin (qNode B hf
        (xIdx (D.kappa (D.blockOrder r')))).1),
      nodesStepLt B.nodes (qNode B hf (xIdx (D.kappa (D.blockOrder r')))) =
        .branch (xIdx (D.kappa (D.blockOrder r'))) next_x →
      let c1 := (next_x true).castLE (Nat.le_of_lt
        (qNode B hf (xIdx (D.kappa (D.blockOrder r')))).isLt)
      nodesStepLt B.nodes c1 = .sink true ∨ c1 = qNode B hf (zIdx (D.blockOrder r')) := by
    intro r'
    induction hr'_idx : r'.1 using Nat.strong_induction_on generalizing r' with
    | ind m ih =>
      subst hr'_idx
      intro next_x hst_x c1
      let b := D.blockOrder r'
      let a := D.kappa b
      have hq_xa_z1 : QueriesAt Bz1.nodes (qNode B hf (xIdx a)) (xIdx a) :=
        (queriesAt_restrictNodes_iff (fixZ n true) B.nodes _ _).mpr
          ⟨queriesAt_qNode hf (xIdx a), by simp⟩
      obtain ⟨next_xa_z1, hst_xa_z1⟩ := hq_xa_z1
      have h1_z1 := h14_3.2.2.1 _ (xIdx a) next_xa_z1 hst_xa_z1
      obtain ⟨_, hbr_z1⟩ := restrictNodes_branch_next (fixZ n true) B.nodes hst_x hst_xa_z1
      have htgt_sink : nodesStepLt Bz1.nodes ((restrictNodes (fixZ n true) B.nodes).2 c1) =
          .sink true := by
        rw [← hbr_z1 true]; exact h1_z1
      cases hst_c1 : nodesStepLt B.nodes c1 with
      | sink bv =>
        left
        have hs1 := restrictNodes_tgt_eq_self_of_sink (fixZ n true) B.nodes hst_c1
        have hs2 := nodesStepLt_restrictNodes_of_sink (fixZ n true) B.nodes hst_c1
        change nodesStepLt (restrictNodes (fixZ n true) B.nodes).1
          ((restrictNodes (fixZ n true) B.nodes).2 c1) = .sink true at htgt_sink
        rw [hs1, hs2] at htgt_sink; cases htgt_sink; rfl
      | branch var_c next_c =>
        right
        have hfix_c : fixZ n true var_c ≠ none := by
          intro hnone
          have hq_z1 : QueriesAt Bz1.nodes c1 var_c :=
            (queriesAt_restrictNodes_iff _ _ _ _).mpr ⟨⟨next_c, hst_c1⟩, hnone⟩
          have hself := restrictNodes_tgt_eq_self_of_queriesAt (fixZ n true) B.nodes
            ⟨next_c, hst_c1⟩ hnone
          rw [hself] at htgt_sink
          obtain ⟨_, hst_z1⟩ := hq_z1
          rw [hst_z1] at htgt_sink; cases htgt_sink
        obtain ⟨k, rfl⟩ : ∃ k : Fin n, var_c = zIdx k := by
          rcases eq_xIdx_or_yIdx_or_zIdx var_c with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
          · simp at hfix_c
          · simp at hfix_c
          · exact ⟨k, rfl⟩
        have hc1_eq : c1 = qNode B hf (zIdx k) :=
          (qNode_eq_of_queriesAt hoa hf ⟨next_c, hst_c1⟩).symm
        let r_k := D.blockOrder.symm k
        have hrk_eq : D.blockOrder r_k = k := Equiv.apply_symm_apply _ k
        have hlt_cx : (qNode B hf (zIdx k)).1 < (qNode B hf (xIdx a)).1 := by
          rw [← hc1_eq]; exact (next_x true).isLt
        have hp_lt : (posOf B hoa hf (xIdx a)).1 < (posOf B hoa hf (zIdx k)).1 :=
          (posOf_lt_iff hoa hf _ _).mpr hlt_cx
        have hd_x := (D.pos_div_three r').1
        have hd_z : (posOf B hoa hf (zIdx k)).1 / 3 = r_k.1 := by
          simpa [hrk_eq] using (D.pos_div_three r_k).2.2
        have hle_rk : r'.1 ≤ r_k.1 := by
          change (posOf B hoa hf (xIdx a)).1 / 3 = r'.1 at hd_x
          omega
        rcases eq_or_lt_of_le hle_rk with hEq | hlt_rk
        · have : r_k = r' := Fin.ext hEq.symm
          rw [hc1_eq, ← hrk_eq, this]
        · exfalso
          have hr'_succ : r'.1 + 1 < n := by omega
          let r'1 : Fin n := ⟨r'.1 + 1, hr'_succ⟩
          let s : BitString (3 * n) := packXYZ' onesVec zerosVec (unitVec b)
          have hcons1 : ∀ var bv, fixX n true var = some bv → s var = bv := by
            intro var bv hv
            rcases eq_xIdx_or_yIdx_or_zIdx var with ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩
            · simp only [fixX_xIdx, Option.some.injEq] at hv; subst hv; simp [s]
            · simp at hv
            · simp at hv
          have hg1 : B.eval s = true := hf s true (by simp [s])
          have hz_below_false : ∀ t : Fin n,
              (qNode B hf (zIdx t)).1 < (qNode B hf (zIdx b)).1 →
              B.nodes.eval s (qNode B hf (zIdx t)) = false := by
            intro t hlt_t
            obtain ⟨uzt, hq_uzt, _, huzt_ev⟩ := h14_2.2.2.1 t
            have hEq_t : qNode B hf (zIdx t) = uzt :=
              isOnceAppearance_restrictBP B (fixX n true) hoa _ _ (zIdx t)
                ((queriesAt_restrictNodes_iff (fixX n true) B.nodes _ _).mpr
                  ⟨queriesAt_qNode hf (zIdx t), by simp⟩) hq_uzt
            have hnot_b : b ∉ remZ B1 (qNode B hf (zIdx t)) :=
              h14_2.2.2.2 (qNode B hf (zIdx b)) b
                ((queriesAt_restrictNodes_iff (fixX n true) B.nodes _ _).mpr
                  ⟨queriesAt_qNode hf (zIdx b), by simp⟩) _ hlt_t
            change B.nodes.eval s (qNode B hf (zIdx t)) = false
            have htgt_t : (restrictNodes (fixX n true) B.nodes).2 (qNode B hf (zIdx t)) =
                qNode B hf (zIdx t) :=
              restrictNodes_tgt_eq_self_of_queriesAt (fixX n true) B.nodes
                (queriesAt_qNode hf (zIdx t)) (by simp)
            rw [← eval_restrictNodes_tgt (fixX n true) B.nodes hcons1, htgt_t]
            change B1.nodes.eval s (qNode B hf (zIdx t)) = false
            rw [hEq_t, huzt_ev s, ← hEq_t]
            refine decide_eq_false fun ⟨q, hq, hzq⟩ => ?_
            have hqb : q = b := by
              simp only [s, packXYZ'_zIdx, unitVec_apply, decide_eq_true_eq] at hzq; exact hzq
            subst hqb; exact hnot_b hq
          have hlt_zk_zb : (qNode B hf (zIdx k)).1 < (qNode B hf (zIdx b)).1 := by
            have hd_zb := (D.pos_div_three r').2.2
            exact (posOf_lt_iff hoa hf (zIdx b) (zIdx k)).mp (by
              change (posOf B hoa hf (zIdx b)).1 / 3 = r'.1 at hd_zb; omega)
          have hno_xa : ¬ ReachesOn B.nodes s B.start (qNode B hf (xIdx a)) := by
            intro hr_xa
            have hev : B.eval s = false := by
              change B.nodes.eval s B.start = false
              rw [reachesOn_eval hr_xa, eval_eq_nodesStepLt, hst_x]
              have hxa : s (xIdx a) = true := by simp [s]
              dsimp only; rw [hxa]
              change B.nodes.eval s c1 = false
              rw [hc1_eq]
              exact hz_below_false k hlt_zk_zb
            rw [hev] at hg1; cases hg1
          have hno_yb : ¬ ReachesOn B.nodes s B.start (qNode B hf (yIdx b)) := by
            intro hr_yb
            obtain ⟨next_yb, hst_yb⟩ := queriesAt_qNode hf (yIdx b)
            let cy0 := (next_yb false).castLE (Nat.le_of_lt (qNode B hf (yIdx b)).isLt)
            have hr_cy0 : ReachesOn B.nodes s B.start cy0 := by
              refine reachesOn_trans hr_yb (ReachesOn.step hst_yb ?_)
              have hyb : s (yIdx b) = false := by simp [s]
              rw [hyb]; exact ReachesOn.refl _
            have htgt_cy0 : (restrictNodes (fixX n false) B.nodes).2 cy0 = uFirst r'1 := by
              have hsp := hblk_spec r'
              simp only [hr'_succ, ↓reduceDIte] at hsp
              rcases hblk_pair r' with ⟨huf, _⟩ | ⟨_, hus⟩
              · obtain ⟨_, nextA, hstA, _, hA0⟩ := hsp.2.2.1
                obtain ⟨nextA', hstA', hnextA'⟩ := nodesStepLt_branch_congr huf hstA
                obtain ⟨_, hbr0⟩ := restrictNodes_branch_next (fixX n false) B.nodes hst_yb hstA'
                rw [← hbr0 false, hnextA' false]
                exact Fin.ext (congrArg Fin.val hA0.2)
              · obtain ⟨_, nextB, hstB, _, hB0⟩ := hsp.2.2.2
                obtain ⟨nextB', hstB', hnextB'⟩ := nodesStepLt_branch_congr hus hstB
                obtain ⟨_, hbr0⟩ := restrictNodes_branch_next (fixX n false) B.nodes hst_yb hstB'
                rw [← hbr0 false, hnextB' false]
                dsimp only at hB0
                exact Fin.ext (congrArg Fin.val hB0)
            by_cases hcy0_eq : cy0 = uFirst r'1
            · have hr_B1 : ReachesOn B1.nodes s B1.start (uFirst r'1) := by
                have hr' := reachesOn_restrictNodes (fixX n true) B.nodes hcons1 hr_cy0
                rw [hcy0_eq] at hr'
                have hfix_uf : (restrictNodes (fixX n true) B.nodes).2 (uFirst r'1) =
                  uFirst r'1 := by
                  rcases hblk_pair r'1 with ⟨h1, _⟩ | ⟨h1, _⟩
                  · rw [h1]; exact restrictNodes_tgt_eq_self_of_queriesAt _ _
                      (queriesAt_qNode hf _) (by simp)
                  · rw [h1]; exact restrictNodes_tgt_eq_self_of_queriesAt _ _
                      (queriesAt_qNode hf _) (by simp)
                rwa [hfix_uf] at hr'
              rcases h14_2.1 (uFirst r'1) (reachesOn_reachable hr_B1) with hct | hdisj
              · exact huFirst_not_const_B1 r'1 hct
              · have hlt_uf : (uFirst r'1).1 < (qNode B hf (zIdx b)).1 := by
                  have h1 : (uFirst r'1).1 < (uSecond r').1 := hnext_lt r' hr'_succ
                  have hba : (uSecond r').1 < (uFirst r').1 := (hblk_spec r').1
                  rcases hblk_pair r' with ⟨_, h2⟩ | ⟨h1', _⟩
                  · rw [← h2]; exact h1
                  · rw [← h1']; exact h1.trans hba
                have hnot_b : b ∉ remZ B1 (uFirst r'1) :=
                  h14_2.2.2.2 (qNode B hf (zIdx b)) b
                    ((queriesAt_restrictNodes_iff (fixX n true) B.nodes _ _).mpr
                      ⟨queriesAt_qNode hf (zIdx b), by simp⟩) _ hlt_uf
                have hev : B.eval s = false := by
                  change B.nodes.eval s B.start = false
                  rw [← eval_restrictNodes_tgt (fixX n true) B.nodes hcons1 B.start]
                  change B1.nodes.eval s B1.start = false
                  rw [reachesOn_eval hr_B1, hdisj s]
                  refine decide_eq_false fun ⟨q, hq, hzq⟩ => ?_
                  have hqb : q = b := by
                    simp only [s, packXYZ'_zIdx, unitVec_apply, decide_eq_true_eq] at hzq
                    exact hzq
                  subst hqb; exact hnot_b hq
                rw [hev] at hg1; cases hg1
            · have hne0' : (restrictNodes (fixX n false) B.nodes).2 cy0 ≠ cy0 := by
                rw [htgt_cy0]; exact Ne.symm hcy0_eq
              obtain ⟨var_c0, _, next_c0, hqc0, hfix_c0⟩ := restrictNodes_tgt_ne_imp _ _ hne0'
              obtain ⟨d, rfl⟩ : ∃ d : Fin n, var_c0 = xIdx d := by
                rcases eq_xIdx_or_yIdx_or_zIdx var_c0 with ⟨d, rfl⟩ | ⟨d, rfl⟩ | ⟨d, rfl⟩
                · exact ⟨d, rfl⟩
                · simp at hfix_c0
                · simp at hfix_c0
              have hq_d : qNode B hf (xIdx d) = cy0 := qNode_eq_of_queriesAt hoa hf ⟨next_c0, hqc0⟩
              have hle_uf : (uFirst r'1).1 ≤ cy0.1 := by
                rw [← htgt_cy0]; exact restrictNodes_tgt_le _ _ cy0
              have hlt_uf_d : (uFirst r'1).1 < (qNode B hf (xIdx d)).1 := by
                rw [hq_d]; exact Nat.lt_of_le_of_ne hle_uf (fun h => hcy0_eq (Fin.ext h.symm))
              have hlt_d_yb : (qNode B hf (xIdx d)).1 < (qNode B hf (yIdx b)).1 := by
                rw [hq_d]; exact (next_yb false).isLt
              let r_d := D.blockOrder.symm (D.kappa.symm d)
              have hrd_eq : D.kappa (D.blockOrder r_d) = d := by simp [r_d]
              have hd_xd : (posOf B hoa hf (xIdx d)).1 / 3 = r_d.1 := by
                simpa [hrd_eq] using (D.pos_div_three r_d).1
              have hd_yb := (D.pos_div_three r').2.1
              have hp_d1 := (posOf_lt_iff hoa hf (yIdx b) (xIdx d)).mpr hlt_d_yb
              have hp_d2 : (posOf B hoa hf (xIdx d)).1 <
                    (posOf B hoa hf (yIdx (D.blockOrder r'1))).1 ∧
                  (posOf B hoa hf (xIdx d)).1 <
                    (posOf B hoa hf (zIdx (D.blockOrder r'1))).1 := by
                have hba1 : (uSecond r'1).1 < (uFirst r'1).1 := (hblk_spec r'1).1
                rcases hblk_pair r'1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · rw [h1] at hba1 hlt_uf_d
                  exact ⟨(posOf_lt_iff hoa hf _ _).mpr hlt_uf_d,
                    (posOf_lt_iff hoa hf _ _).mpr (by rw [← h2]; exact hba1.trans hlt_uf_d)⟩
                · rw [h1] at hba1 hlt_uf_d
                  exact ⟨(posOf_lt_iff hoa hf _ _).mpr (by rw [← h2]; exact hba1.trans hlt_uf_d),
                    (posOf_lt_iff hoa hf _ _).mpr hlt_uf_d⟩
              have hd_y1 := (D.pos_div_three r'1).2.1
              have hcases_rd : r_d = r' ∨ r_d = r'1 := by
                change (posOf B hoa hf (yIdx b)).1 / 3 = r'.1 at hd_yb
                have hp_d2_y := hp_d2.1
                dsimp only [r'1] at hd_y1 hp_d2_y
                rcases (by dsimp only [r'1]; omega : r_d.1 = r'.1 ∨ r_d.1 = r'1.1) with h | h
                · exact .inl (Fin.ext h)
                · exact .inr (Fin.ext h)
              rcases hcases_rd with hEq_r | hEq_r1
              · have hda : d = a := by rw [← hrd_eq, hEq_r]
                subst hda; exact hno_xa (hq_d ▸ hr_cy0)
              · have hlt_d_zb : (qNode B hf (xIdx d)).1 < (qNode B hf (zIdx b)).1 := by
                  have hd_zb := (D.pos_div_three r').2.2
                  exact (posOf_lt_iff hoa hf (zIdx b) (xIdx d)).mp (by
                    change (posOf B hoa hf (zIdx b)).1 / 3 = r'.1 at hd_zb
                    rw [hEq_r1] at hd_xd; dsimp [r'1] at hd_xd; omega)
                let c1' := (next_c0 true).castLE (Nat.le_of_lt cy0.isLt)
                have hq_xd_z1 : QueriesAt Bz1.nodes cy0 (xIdx d) :=
                  (queriesAt_restrictNodes_iff (fixZ n true) B.nodes _ _).mpr ⟨⟨next_c0, hqc0⟩,
                    by simp⟩
                obtain ⟨next_xd_z1, hst_xd_z1⟩ := hq_xd_z1
                have h1_z1' := h14_3.2.2.1 _ (xIdx d) next_xd_z1 hst_xd_z1
                obtain ⟨_, hbr_z1'⟩ :=
                  restrictNodes_branch_next (fixZ n true) B.nodes hqc0 hst_xd_z1
                have htgt_sink' : nodesStepLt Bz1.nodes
                    ((restrictNodes (fixZ n true) B.nodes).2 c1') = .sink true := by
                  rw [← hbr_z1' true]; exact h1_z1'
                cases hst_c1' : nodesStepLt B.nodes c1' with
                | sink bv =>
                  have hs1 := restrictNodes_tgt_eq_self_of_sink (fixZ n true) B.nodes hst_c1'
                  have hs2 := nodesStepLt_restrictNodes_of_sink (fixZ n true) B.nodes hst_c1'
                  change nodesStepLt (restrictNodes (fixZ n true) B.nodes).1
                    ((restrictNodes (fixZ n true) B.nodes).2 c1') = .sink true at htgt_sink'
                  rw [hs1, hs2] at htgt_sink'; cases htgt_sink'
                  have hd_eq : D.kappa (D.blockOrder r'1) = d := by rw [← hEq_r1, hrd_eq]
                  refine dagger_of_queriesAt D (D.blockOrder r'1)
                    (hd_eq ▸ ⟨next_c0, hqc0⟩) (hd_eq ▸ hp_d2.1) (hd_eq ▸ hp_d2.2)
                    next_c0 (hd_eq ▸ hqc0) fun w' => ?_
                  rw [eval_eq_nodesStepLt]
                  change (match nodesStepLt B.nodes c1' with | _ => _) = true
                  rw [hst_c1']
                | branch var_c1' next_c1' =>
                  have hfix_c1' : fixZ n true var_c1' ≠ none := by
                    intro hnone
                    have hq_z1' : QueriesAt Bz1.nodes c1' var_c1' :=
                      (queriesAt_restrictNodes_iff _ _ _ _).mpr ⟨⟨next_c1', hst_c1'⟩, hnone⟩
                    have hself := restrictNodes_tgt_eq_self_of_queriesAt (fixZ n true) B.nodes
                      ⟨next_c1', hst_c1'⟩ hnone
                    rw [hself] at htgt_sink'
                    obtain ⟨_, hst_z1'⟩ := hq_z1'
                    rw [hst_z1'] at htgt_sink'; cases htgt_sink'
                  obtain ⟨t, rfl⟩ : ∃ t : Fin n, var_c1' = zIdx t := by
                    rcases eq_xIdx_or_yIdx_or_zIdx var_c1' with ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩
                    · simp at hfix_c1'
                    · simp at hfix_c1'
                    · exact ⟨t, rfl⟩
                  have hc1'_eq : c1' = qNode B hf (zIdx t) :=
                    (qNode_eq_of_queriesAt hoa hf ⟨next_c1', hst_c1'⟩).symm
                  have hlt_zt_zb : (qNode B hf (zIdx t)).1 < (qNode B hf (zIdx b)).1 := by
                    have h1 : c1'.1 < cy0.1 := (next_c0 true).isLt
                    rw [hc1'_eq] at h1; rw [← hq_d] at h1; exact h1.trans hlt_d_zb
                  have hev : B.eval s = false := by
                    change B.nodes.eval s B.start = false
                    rw [reachesOn_eval hr_cy0, eval_eq_nodesStepLt, hqc0]
                    have hxd : s (xIdx d) = true := by simp [s]
                    dsimp only; rw [hxd]
                    change B.nodes.eval s c1' = false
                    rw [hc1'_eq]
                    exact hz_below_false t hlt_zt_zb
                  rw [hev] at hg1; cases hg1
          have hr_zb : ReachesOn B.nodes s B.start (qNode B hf (zIdx b)) :=
            reachesOn_onesX_unitZ_zNode hoa hf le_rfl
          have hentry := exists_triplet_entry hoa hf D
            ⟨zIdx b, queriesAt_qNode hf (zIdx b), (D.pos_div_three r').2.2⟩ hr_zb
          have hex_v0 : ∃ v₀ : Fin B.size, ∃ var_v0 : Fin (3 * n),
              QueriesAt B.nodes v₀ var_v0 ∧
              (posOf B hoa hf var_v0).1 / 3 = r'.1 ∧
              (uFirst r').1 ≤ v₀.1 ∧
              ReachesOn B.nodes s B.start v₀ := by
            rcases hentry with ⟨var_s, hqs, hdiv_s, _⟩ |
                ⟨r'', u', v₀, var_u', var_v0, next_u', hlt'', hru', hstu', hdiv'',
                 hstep', hqv0, hdiv0, _⟩
            · have hr0 : r'.1 = 0 := by
                have hle0 : (uFirst ⟨0, by omega⟩).1 ≤ B.start.1 := by
                  have := restrictNodes_tgt_le (fixX n false) B.nodes B.start
                  change B0.start.1 ≤ B.start.1 at this
                  rwa [hstart0' (by omega)] at this
                have hp_s_le : (posOf B hoa hf var_s).1 ≤
                    (posOf B hoa hf (yIdx (D.blockOrder ⟨0, by omega⟩))).1 ∨
                    (posOf B hoa hf var_s).1 ≤
                    (posOf B hoa hf (zIdx (D.blockOrder ⟨0, by omega⟩))).1 := by
                  have hq_s := qNode_eq_of_queriesAt hoa hf hqs
                  rcases hblk_pair ⟨0, by omega⟩ with ⟨h1, _⟩ | ⟨h1, _⟩
                  · left; rw [h1] at hle0
                    rcases eq_or_lt_of_le hle0 with hEq | hlt
                    · have : var_s = yIdx (D.blockOrder ⟨0, by omega⟩) :=
                        qNode_injective hf (hq_s.trans (Fin.ext hEq.symm))
                      rw [this]
                    · exact ((posOf_lt_iff hoa hf _ _).mpr (by rw [hq_s]; exact hlt)).le
                  · right; rw [h1] at hle0
                    rcases eq_or_lt_of_le hle0 with hEq | hlt
                    · have : var_s = zIdx (D.blockOrder ⟨0, by omega⟩) :=
                        qNode_injective hf (hq_s.trans (Fin.ext hEq.symm))
                      rw [this]
                    · exact ((posOf_lt_iff hoa hf _ _).mpr (by rw [hq_s]; exact hlt)).le
                have h0y := (D.pos_div_three ⟨0, by omega⟩).2.1
                have h0z := (D.pos_div_three ⟨0, by omega⟩).2.2
                dsimp only at h0y h0z
                rcases hp_s_le with h | h <;> omega
              have hle_uf : (uFirst r').1 ≤ B.start.1 := by
                have := restrictNodes_tgt_le (fixX n false) B.nodes B.start
                change B0.start.1 ≤ B.start.1 at this
                rw [hstart0' (by omega)] at this
                have hr_eq : r' = ⟨0, by omega⟩ := Fin.ext hr0
                simpa [hr_eq] using this
              exact ⟨B.start, var_s, hqs, hdiv_s, hle_uf, ReachesOn.refl _⟩
            · rcases hvar_of_div r'' var_u' hdiv'' with hux | huy | huz
              · exfalso
                subst hux
                have hu'_eq : u' = qNode B hf (xIdx (D.kappa (D.blockOrder r''))) :=
                  (qNode_eq_of_queriesAt hoa hf ⟨next_u', hstu'⟩).symm
                have hih := ih r''.1 hlt'' r'' rfl (hu'_eq ▸ next_u') (by cases hu'_eq; exact hstu')
                have hsx : s (xIdx (D.kappa (D.blockOrder r''))) = true := by simp [s]
                rw [hsx] at hstep'
                have hc_eq : ((hu'_eq ▸ next_u') true).castLE
                    (Nat.le_of_lt (qNode B hf (xIdx (D.kappa (D.blockOrder r'')))).isLt) = v₀ := by
                  cases hu'_eq; exact hstep'
                rw [hc_eq] at hih
                rcases hih with hsink_v0 | hv0_z
                · obtain ⟨_, hstv0⟩ := hqv0; rw [hsink_v0] at hstv0; cases hstv0
                · have hvar_eq : var_v0 = zIdx (D.blockOrder r'') :=
                    qNode_injective hf ((qNode_eq_of_queriesAt hoa hf hqv0).trans hv0_z)
                  rw [hvar_eq] at hdiv0
                  have := (D.pos_div_three r'').2.2
                  omega
              · have hsy : s var_u' = false := by rw [huy]; simp [s]
                rw [hsy] at hstep'
                have hsp'' := hblk_spec r''
                have hr''1 : r''.1 + 1 < n := by omega
                simp only [hr''1, ↓reduceDIte] at hsp''
                have htgt0_v0 : (restrictNodes (fixX n false) B.nodes).2 v₀ =
                    uFirst ⟨r''.1 + 1, hr''1⟩ := by
                  rcases hblk_pair r'' with ⟨h1, _⟩ | ⟨_, h2⟩
                  · obtain ⟨varA, nextA, hstA, _, hA0⟩ := hsp''.2.2.1
                    have hu'_eq : uFirst r'' = u' := by
                      rw [h1]; exact qNode_eq_of_queriesAt hoa hf (huy ▸ ⟨next_u', hstu'⟩)
                    obtain ⟨nextA', hstA', hnextA'⟩ := nodesStepLt_branch_congr hu'_eq hstA
                    obtain ⟨_, hstA_B⟩ := (queriesAt_restrictNodes (fixX n false) B.nodes u' varA
                      ⟨nextA', hstA'⟩).1
                    rw [hstu'] at hstA_B
                    obtain ⟨hvar_eq, _⟩ := BranchingProgram.Step.branch.inj hstA_B.symm
                    have hstA'' : nodesStepLt (restrictNodes (fixX n false) B.nodes).1 u' =
                        .branch var_u' nextA' := hvar_eq ▸ hstA'
                    obtain ⟨_, hbr0⟩ :=
                      restrictNodes_branch_next (fixX n false) B.nodes hstu' hstA''
                    rw [← hstep', ← hbr0 false, hnextA' false]
                    exact Fin.ext (congrArg Fin.val hA0.2)
                  · obtain ⟨varB, nextB, hstB, _, hB0⟩ := hsp''.2.2.2
                    have hu'_eq : uSecond r'' = u' := by
                      rw [h2]; exact qNode_eq_of_queriesAt hoa hf (huy ▸ ⟨next_u', hstu'⟩)
                    obtain ⟨nextB', hstB', hnextB'⟩ := nodesStepLt_branch_congr hu'_eq hstB
                    obtain ⟨_, hstB_B⟩ := (queriesAt_restrictNodes (fixX n false) B.nodes u' varB
                      ⟨nextB', hstB'⟩).1
                    rw [hstu'] at hstB_B
                    obtain ⟨hvar_eq, _⟩ := BranchingProgram.Step.branch.inj hstB_B.symm
                    have hstB'' : nodesStepLt (restrictNodes (fixX n false) B.nodes).1 u' =
                        .branch var_u' nextB' := hvar_eq ▸ hstB'
                    obtain ⟨_, hbr0⟩ :=
                      restrictNodes_branch_next (fixX n false) B.nodes hstu' hstB''
                    rw [← hstep', ← hbr0 false, hnextB' false]
                    dsimp only at hB0
                    exact Fin.ext (congrArg Fin.val hB0)
                have hle_uf : (uFirst r').1 ≤ v₀.1 := by
                  have h1 := hblk_mono ⟨r''.1 + 1, hr''1⟩ r' (by dsimp; omega)
                  have h2 := restrictNodes_tgt_le (fixX n false) B.nodes v₀
                  rw [htgt0_v0] at h2; exact h1.trans h2
                exact ⟨v₀, var_v0, hqv0, hdiv0, hle_uf, reachesOn_trans hru'
                  (ReachesOn.step hstu' (by rw [hsy, hstep']; exact ReachesOn.refl _))⟩
              · have hne_b : D.blockOrder r'' ≠ b := fun h => by
                  have := congrArg Fin.val (D.blockOrder.injective h); omega
                have hsz : s var_u' = false := by rw [huz]; simp [s, hne_b]
                rw [hsz] at hstep'
                have hsp'' := hblk_spec r''
                have hr''1 : r''.1 + 1 < n := by omega
                simp only [hr''1, ↓reduceDIte] at hsp''
                have htgt0_v0 : (restrictNodes (fixX n false) B.nodes).2 v₀ =
                    uFirst ⟨r''.1 + 1, hr''1⟩ := by
                  rcases hblk_pair r'' with ⟨_, h2⟩ | ⟨h1, _⟩
                  · obtain ⟨varB, nextB, hstB, _, hB0⟩ := hsp''.2.2.2
                    have hu'_eq : uSecond r'' = u' := by
                      rw [h2]; exact qNode_eq_of_queriesAt hoa hf (huz ▸ ⟨next_u', hstu'⟩)
                    obtain ⟨nextB', hstB', hnextB'⟩ := nodesStepLt_branch_congr hu'_eq hstB
                    obtain ⟨_, hstB_B⟩ := (queriesAt_restrictNodes (fixX n false) B.nodes u' varB
                      ⟨nextB', hstB'⟩).1
                    rw [hstu'] at hstB_B
                    obtain ⟨hvar_eq, _⟩ := BranchingProgram.Step.branch.inj hstB_B.symm
                    have hstB'' : nodesStepLt (restrictNodes (fixX n false) B.nodes).1 u' =
                        .branch var_u' nextB' := hvar_eq ▸ hstB'
                    obtain ⟨_, hbr0⟩ :=
                      restrictNodes_branch_next (fixX n false) B.nodes hstu' hstB''
                    rw [← hstep', ← hbr0 false, hnextB' false]
                    dsimp only at hB0
                    exact Fin.ext (congrArg Fin.val hB0)
                  · obtain ⟨varA, nextA, hstA, _, hA0⟩ := hsp''.2.2.1
                    have hu'_eq : uFirst r'' = u' := by
                      rw [h1]; exact qNode_eq_of_queriesAt hoa hf (huz ▸ ⟨next_u', hstu'⟩)
                    obtain ⟨nextA', hstA', hnextA'⟩ := nodesStepLt_branch_congr hu'_eq hstA
                    obtain ⟨_, hstA_B⟩ := (queriesAt_restrictNodes (fixX n false) B.nodes u' varA
                      ⟨nextA', hstA'⟩).1
                    rw [hstu'] at hstA_B
                    obtain ⟨hvar_eq, _⟩ := BranchingProgram.Step.branch.inj hstA_B.symm
                    have hstA'' : nodesStepLt (restrictNodes (fixX n false) B.nodes).1 u' =
                        .branch var_u' nextA' := hvar_eq ▸ hstA'
                    obtain ⟨_, hbr0⟩ :=
                      restrictNodes_branch_next (fixX n false) B.nodes hstu' hstA''
                    rw [← hstep', ← hbr0 false, hnextA' false]
                    exact Fin.ext (congrArg Fin.val hA0.2)
                have hle_uf : (uFirst r').1 ≤ v₀.1 := by
                  have h1 := hblk_mono ⟨r''.1 + 1, hr''1⟩ r' (by dsimp; omega)
                  have h2 := restrictNodes_tgt_le (fixX n false) B.nodes v₀
                  rw [htgt0_v0] at h2; exact h1.trans h2
                exact ⟨v₀, var_v0, hqv0, hdiv0, hle_uf, reachesOn_trans hru'
                  (ReachesOn.step hstu' (by rw [hsz, hstep']; exact ReachesOn.refl _))⟩
          obtain ⟨v₀, var_v0, hqv0, hdiv0, hle_uf, hrv0⟩ := hex_v0
          have hv0_eq : v₀ = qNode B hf var_v0 := (qNode_eq_of_queriesAt hoa hf hqv0).symm
          rcases hvar_of_div r' var_v0 hdiv0 with rfl | rfl | rfl
          · exact hno_xa (hv0_eq ▸ hrv0)
          · exact hno_yb (hv0_eq ▸ hrv0)
          · have hzb_uf : uFirst r' = qNode B hf (zIdx b) ∧ uSecond r' = qNode B hf (yIdx b) := by
              rcases hblk_pair r' with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exfalso
                have hba : (uSecond r').1 < (uFirst r').1 := (hblk_spec r').1
                rw [hv0_eq, ← h2] at hle_uf; omega
              · exact ⟨h1, h2⟩
            obtain ⟨next_zb, hst_zb⟩ := queriesAt_qNode hf (zIdx b)
            let cz1 := (next_zb true).castLE (Nat.le_of_lt (qNode B hf (zIdx b)).isLt)
            have hr_cz1 : ReachesOn B.nodes s B.start cz1 := by
              refine reachesOn_trans (hv0_eq ▸ hrv0) (ReachesOn.step hst_zb ?_)
              have hzb : s (zIdx b) = true := by simp [s]
              rw [hzb]; exact ReachesOn.refl _
            obtain ⟨_, nextA, hstA, hA1, _⟩ := (hblk_spec r').2.2.1
            obtain ⟨nextA', hstA', hnextA'⟩ := nodesStepLt_branch_congr hzb_uf.1 hstA
            obtain ⟨_, hbr0⟩ := restrictNodes_branch_next (fixX n false) B.nodes hst_zb hstA'
            have htgt_cz1 : (restrictNodes (fixX n false) B.nodes).2 cz1 = qNode B hf (yIdx b) := by
              rw [← hbr0 true, hnextA' true]
              have hA1v := congrArg Fin.val hA1
              exact Fin.ext (by simpa [hzb_uf.2] using hA1v)
            by_cases hcz1 : cz1 = qNode B hf (yIdx b)
            · exact hno_yb (hcz1 ▸ hr_cz1)
            · have hne' : (restrictNodes (fixX n false) B.nodes).2 cz1 ≠ cz1 := by
                rw [htgt_cz1]; exact Ne.symm hcz1
              obtain ⟨var_c', _, next_c', hqc', hfix_c'⟩ := restrictNodes_tgt_ne_imp _ _ hne'
              obtain ⟨d, rfl⟩ : ∃ d : Fin n, var_c' = xIdx d := by
                rcases eq_xIdx_or_yIdx_or_zIdx var_c' with ⟨d, rfl⟩ | ⟨d, rfl⟩ | ⟨d, rfl⟩
                · exact ⟨d, rfl⟩
                · simp at hfix_c'
                · simp at hfix_c'
              have hq_d : qNode B hf (xIdx d) = cz1 := qNode_eq_of_queriesAt hoa hf ⟨next_c', hqc'⟩
              have hle_y : (qNode B hf (yIdx b)).1 ≤ cz1.1 := by
                rw [← htgt_cz1]; exact restrictNodes_tgt_le _ _ cz1
              have hlt1 : (qNode B hf (yIdx b)).1 < (qNode B hf (xIdx d)).1 := by
                rw [hq_d]; exact Nat.lt_of_le_of_ne hle_y (fun h => hcz1 (Fin.ext h.symm))
              have hlt2 : (qNode B hf (xIdx d)).1 < (qNode B hf (zIdx b)).1 := by
                rw [hq_d]; exact (next_zb true).isLt
              have hp1 := (posOf_lt_iff hoa hf (zIdx b) (xIdx d)).mpr hlt2
              have hp2 := (posOf_lt_iff hoa hf (xIdx d) (yIdx b)).mpr hlt1
              have hdy := (D.pos_div_three r').2.1
              have hdz := (D.pos_div_three r').2.2
              have hdiv_d : (posOf B hoa hf (xIdx d)).1 / 3 = r'.1 := by
                change (posOf B hoa hf (yIdx b)).1 / 3 = r'.1 at hdy
                change (posOf B hoa hf (zIdx b)).1 / 3 = r'.1 at hdz
                omega
              rcases hvar_of_div r' (xIdx d) hdiv_d with hda | h1 | h2
              · have hda' : d = a := xIdx_injective hda
                subst hda'; exact hno_xa (hq_d ▸ hr_cz1)
              · exact absurd h1 (xIdx_ne_yIdx _ _)
              · exact absurd h2 (xIdx_ne_zIdx _ _)
  exact ⟨{
    uFirst := uFirst
    uSecond := uSecond
    start_eq := hstart0'
    spec := hblk_spec
    pair := hblk_pair
    mono := hblk_mono
    next_lt := hnext_lt
    hr_zeros_uFirst := hr_zeros_uFirst
    eval_B0_zeros := h0_B0
    var_of_div := hvar_of_div
    uFirst_not_const_B1 := huFirst_not_const_B1
    x_one_own_or_sink := hx_one_own_or_sink
  }⟩

end BlockSetup

end

end Papers.lipics_itcs_2025_54
