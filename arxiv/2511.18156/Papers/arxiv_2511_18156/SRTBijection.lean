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

public import PaperLib.Combinatorics.Young.RimHookRemoval
public import Papers.arxiv_2511_18156.PermDecomp
public import Papers.arxiv_2511_18156.SpecialRimHook
public import Papers.arxiv_2511_18156.Tableaux
public import Papers.arxiv_2511_18156.TunnelHook

/-!
# Weight-Preserving Bijection $\xi_\lambda$ and SRT--THC Intersection

Formalizes Section 6.3 Part 1 (`thcNonneg`, `xi`, `thm:wt-preserving-bij-SRT-THC`,
`RimHookTableau`, `thcToRimHookTableau`, `lem: intersection-of-srt-and-thc`, and the
intersection identity `perm(T) = permSRT(R)` / `xi(R) = T`) of `arXiv:2511.18156v1`, together
with concrete SRT witnesses under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2511_18156

open Finset
open Equiv (Perm)
open Equiv.Perm (viaFintypeEmbedding_apply_notMem_range viaFintypeEmbedding_apply_image)
open YoungDiagram (ofPartition colLen_zero_ofPartition rowLen_ofPartition mem_iff_lt_rowLen
  mem_iff_lt_colLen mem_cells)


/-! ### Weight-Preserving Bijection $\xi_\lambda$ and Intersection (`sec:connections`) -/

section SRTTHCBijection

/-- The finite set $\mathrm{THC}_\lambda^{\ge 0}$ of tunnel hook coverings of shape
`partitionToComp lam` with $\Delta_i(T) \ge 0$ for all $i$. -/
def thcNonneg {n : ℕ} (lam : n.Partition) : Finset (THC (partitionToComp lam)) :=
  Finset.univ.filter fun T ↦ ∀ i, 0 ≤ T.delta i
@[simp] theorem mem_thcNonneg_iff {n : ℕ} (lam : n.Partition) (T : THC (partitionToComp lam)) :
    T ∈ thcNonneg lam ↔ ∀ i, 0 ≤ T.delta i := by simp [thcNonneg]

private lemma ptc_val_eq {n : ℕ} (lam : n.Partition) (i : Fin (partitionToComp lam).length) :
    ((partitionToComp lam)[i].val : ℤ) = ((ofPartition lam).rowLen i.1 : ℤ) := by
  exact_mod_cast partitionToComp_getElem_eq_rowLen lam i.1 i.2

/-- The map $\xi_\lambda : \mathrm{SRT}_\lambda \to \mathrm{THC}_\lambda^{\ge 0}$ sending `R` to
the unique tunnel hook covering of shape `λ` with `perm = permSRT R`. -/
noncomputable def xi {n : ℕ} (lam : n.Partition)
    (R : SpecialRimHookTableau (ofPartition lam)) : ↥(thcNonneg lam) :=
  let e := finCongr (length_partitionToComp lam).symm
  let T : THC (partitionToComp lam) := permToTHC _ (e.permCongr (permSRT R))
  ⟨T, (mem_thcNonneg_iff lam T).mpr fun i ↦ by
    have hp : (T.perm i : ℕ) = (permSRT R (e.symm i) : ℕ) := by dsimp [T]; rw [perm_permToTHC]; rfl
    have hg := gamma_eq R (e.symm i)
    rw [T.delta_eq, ptc_val_eq, hp]; dsimp [e] at hg ⊢; omega⟩

/-- **`thm:wt-preserving-bij-SRT-THC`**: $\xi_\lambda$ is a bijection between
$\mathrm{SRT}_\lambda$ and $\mathrm{THC}_\lambda^{\ge 0}$. -/
noncomputable def xiEquiv {n : ℕ} (lam : n.Partition) :
    SpecialRimHookTableau (ofPartition lam) ≃ ↥(thcNonneg lam) where
  toFun := xi lam
  invFun T :=
    let e := finCongr (length_partitionToComp lam)
    permToSRT lam (e.permCongr T.1.perm) fun i ↦ by
      have h0 := (mem_thcNonneg_iff lam T.1).mp T.2 (e.symm i)
      rw [T.1.delta_eq, ptc_val_eq] at h0
      change 0 ≤ ((ofPartition lam).rowLen i.1 : ℤ) + (T.1.perm (e.symm i) : ℕ) - (i.1 : ℤ) at h0
      change 0 ≤ ((ofPartition lam).rowLen i.1 : ℤ) - (i.1 : ℤ) + (T.1.perm (e.symm i) : ℕ)
      omega
  left_inv R := permSRT_injective (by
    rw [permSRT_permToSRT]; ext i; dsimp [xi]; rw [perm_permToTHC]
    exact congrArg (fun x ↦ (permSRT R x : ℕ)) (Fin.ext rfl))
  right_inv T := Subtype.ext ((thcEquivPerm _).injective (by
    ext i; dsimp [xi]; rw [perm_permToTHC, permSRT_permToSRT]
    exact congrArg (fun x ↦ (T.1.perm x : ℕ)) (Fin.ext rfl)))

@[simp] theorem xiEquiv_apply {n : ℕ} (lam : n.Partition)
    (R : SpecialRimHookTableau (ofPartition lam)) : xiEquiv lam R = xi lam R := rfl

theorem perm_xi {n : ℕ} (lam : n.Partition) (R : SpecialRimHookTableau (ofPartition lam)) :
    (finCongr (length_partitionToComp lam)).permCongr (xi lam R).1.perm = permSRT R := by
  ext i; dsimp [xi]; rw [perm_permToTHC]; exact congrArg (fun x ↦ (permSRT R x : ℕ)) (Fin.ext rfl)

theorem perm_xi_val {n : ℕ} (lam : n.Partition) (R : SpecialRimHookTableau (ofPartition lam))
    (i : Fin (partitionToComp lam).length) :
    ((xi lam R).1.perm i : ℕ) = (permSRT R ⟨i.1, (length_partitionToComp lam) ▸ i.2⟩ : ℕ) := by
  dsimp [xi]; rw [perm_permToTHC]; exact congrArg (fun x ↦ (permSRT R x : ℕ)) (Fin.ext rfl)

/-- **`thm:wt-preserving-bij-SRT-THC` (weight preservation)**: $\Gamma(R) = \Delta(\xi_\lambda(R))$.
-/
theorem delta_xi {n : ℕ} (lam : n.Partition) (R : SpecialRimHookTableau (ofPartition lam))
    (i : Fin lam.parts.card) :
    (R.gamma i : ℤ) = (xi lam R).1.delta (finCongr (length_partitionToComp lam).symm i) := by
  let j := finCongr (length_partitionToComp lam).symm i
  have hp : ((xi lam R).1.perm j : ℕ) = (permSRT R i : ℕ) :=
    (perm_xi_val lam R j).trans (congrArg (fun x ↦ (permSRT R x : ℕ)) (Fin.ext rfl))
  have hg := gamma_eq R i; rw [(xi lam R).1.delta_eq j, ptc_val_eq, hp]; dsimp [j] at hg ⊢; omega

theorem sgn_xi {n : ℕ} (lam : n.Partition) (R : SpecialRimHookTableau (ofPartition lam)) :
    (xi lam R).1.sgn = R.sgn := by
  rw [(xi lam R).1.sgn_eq, sgn_permSRT, ← perm_xi lam R, Equiv.Perm.sign_permCongr]

theorem content_xi {n : ℕ} (lam : n.Partition) (R : SpecialRimHookTableau (ofPartition lam)) :
    (xi lam R).1.content = NSym.flattenIntSeq fun i ↦ (R.gamma i : ℤ) := by
  rw [TunnelHookCovering.content_def, NSym.flattenIntSeq_def, NSym.flattenIntSeq_def]
  congr 1; refine List.ext_getElem (by simp) fun k _ hk₂ ↦ ?_
  simp only [List.getElem_ofFn]; exact (delta_xi lam R ⟨k, by simpa using hk₂⟩).symm

theorem decComp_content_xi {n : ℕ} (lam : n.Partition)
    (R : SpecialRimHookTableau (ofPartition lam)) :
    Equiv.cast (congrArg Nat.Partition (content_xi lam R ▸ content_weight_eq R))
      (decComp (xi lam R).1.content) = R.content := by
  apply Nat.Partition.ext
  rw [TauCeti.parts_equivCast (content_xi lam R ▸ content_weight_eq R), decComp_parts,
    content_xi lam R, SpecialRimHookTableau.content_def,
    TauCeti.parts_equivCast (content_weight_eq R), decComp_parts]

/-- A set-theoretic partition of a Young diagram `μ` into rim hooks
(`lem: intersection-of-srt-and-thc`). -/
@[ext] structure RimHookTableau (μ : YoungDiagram) where
  /-- The constituent rim hooks partitioning `μ`. -/
  blocks : Finset (Finset (ℕ × ℕ))
  isRimHook : ∀ g ∈ blocks, IsRimHookCells g
  disjoint : (blocks : Set (Finset (ℕ × ℕ))).PairwiseDisjoint id
  cover : blocks.biUnion id = μ.cells

/-- Canonical embedding forgetting the first-column requirement of `SpecialRimHookTableau`. -/
def SpecialRimHookTableau.toRimHookTableau {μ : YoungDiagram} :
    SpecialRimHookTableau μ ↪ RimHookTableau μ where
  toFun R := ⟨R.blocks, fun g hg ↦ (R.isSpecial g hg).1, R.disjoint, R.cover⟩
  inj' _ _ h := SpecialRimHookTableau.ext (congrArg RimHookTableau.blocks h)

@[simp] theorem SpecialRimHookTableau.toRimHookTableau_blocks {μ : YoungDiagram}
    (R : SpecialRimHookTableau μ) : R.toRimHookTableau.blocks = R.blocks := rfl

/-- Characterization of `SpecialRimHookTableau` inside `RimHookTableau`: every block has terminal
cell in column `0`. -/
theorem mem_range_srtToRimHookTableau_iff {μ : YoungDiagram} (R : RimHookTableau μ) :
    R ∈ Set.range SpecialRimHookTableau.toRimHookTableau ↔ ∀ g ∈ R.blocks, termCol g = 0 := by
  refine ⟨fun ⟨R₀, hR₀⟩ g hg ↦ termCol_eq_zero_of_isSpecial
      (R₀.isSpecial g (by rw [← SpecialRimHookTableau.toRimHookTableau_blocks R₀, hR₀]; exact hg)),
    fun hcol ↦ ⟨⟨R.blocks, fun g hg ↦ ⟨R.isRimHook g hg, termRow g, ?_⟩, R.disjoint, R.cover⟩,
      rfl⟩⟩
  have hm := termCell_mem (R.isRimHook g hg); rwa [termCell_def, hcol g hg] at hm

private lemma isRimHook_sdiff_spec {α β : YoungDiagram} {a b : ℕ} (hrim : α.IsRimHook β)
    (hab : a ≤ b) (hrows : α.rimHookRows β = Icc a b) :
    let g := α.cells \ β.cells
    IsRimHookCells g ∧ initRow g = a ∧ termRow g = b ∧
      initCol g = α.rowLen a - 1 ∧ termCol g = β.rowLen b := by
  let g := α.cells \ β.cells; have hg : IsRimHookCells g := ⟨α, β, hrim, rfl⟩
  have hmg {r c : ℕ} : (r, c) ∈ g ↔ β.rowLen r ≤ c ∧ c < α.rowLen r := by
    simp [g, mem_cells, mem_iff_lt_rowLen, and_comm]
  have ha_lt := YoungDiagram.rowLen_lt_of_rimHookRows_eq_Icc hrows le_rfl hab
  have hb_lt := YoungDiagram.rowLen_lt_of_rimHookRows_eq_Icc hrows hab le_rfl
  have ha_mem : (a, α.rowLen a - 1) ∈ g := hmg.mpr ⟨by omega, by omega⟩
  have hb_mem : (b, β.rowLen b) ∈ g := hmg.mpr ⟨le_rfl, hb_lt⟩
  have hi_mem := hmg.mp (initCell_mem hg); have ht_mem := hmg.mp (termCell_mem hg)
  have hi_ab := mem_Icc.mp (hrows ▸ YoungDiagram.mem_rimHookRows.mpr (hi_mem.1.trans_lt hi_mem.2))
  have ht_ab := mem_Icc.mp (hrows ▸ YoungDiagram.mem_rimHookRows.mpr (ht_mem.1.trans_lt ht_mem.2))
  have ha_eq : initRow g = a := le_antisymm (initRow_le_fst ha_mem) hi_ab.1
  have hb_eq : termRow g = b := le_antisymm ht_ab.2 (fst_le_termRow hb_mem)
  refine ⟨hg, ha_eq, hb_eq, le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · have : initCol g < α.rowLen a := ha_eq ▸ hi_mem.2; change initCol g ≤ α.rowLen a - 1; omega
  · have hflt : (a, α.rowLen a - 1) ∈ g.filter (·.1 = initRow g) :=
      mem_filter.mpr ⟨ha_mem, ha_eq.symm⟩
    change α.rowLen a - 1 ≤ initCol g
    have hinit : initCol g = if h : (g.filter fun c ↦ c.1 = initRow g).Nonempty
      then ((g.filter fun c ↦ c.1 = initRow g).image Prod.snd).max' (h.image _) else 0 := rfl
    rw [hinit]; split_ifs with hne
    exacts [le_max' _ _ (mem_image_of_mem Prod.snd hflt), absurd ⟨_, hflt⟩ hne]
  · have hflt : (b, β.rowLen b) ∈ g.filter (·.1 = termRow g) :=
      mem_filter.mpr ⟨hb_mem, hb_eq.symm⟩
    change termCol g ≤ β.rowLen b
    have hterm : termCol g = if h : (g.filter fun c ↦ c.1 = termRow g).Nonempty
      then ((g.filter fun c ↦ c.1 = termRow g).image Prod.snd).min' (h.image _) else 0 := rfl
    rw [hterm]; split_ifs with hne
    exacts [min'_le _ _ (mem_image_of_mem Prod.snd hflt), absurd ⟨_, hflt⟩ hne]
  · exact hb_eq ▸ ht_mem.1

private lemma image_diag0_eq_image_perm {ℓ : ℕ} {a : Fin ℓ → ℤ} (T : TunnelHookCovering a)
    (r₀ : Fin ℓ) :
    (Ici r₀).image (fun u ↦ diag0 u.1 (T.nu r₀.1 u)) =
      (Ici r₀).image (fun j ↦ ((T.perm j : ℕ) : ℤ)) := by
  let f (k : ℕ) (u : Fin ℓ) : ℤ := diag0 u.1 (T.nu k u)
  have hstep_sub {k : ℕ} (hk : k + 1 < ℓ) :
      (Ici (⟨k + 1, hk⟩ : Fin ℓ)).image (f (k + 1)) ⊆
        (Ici ⟨k, Nat.lt_of_succ_lt hk⟩).image (f k) := by
    intro x hx; rcases mem_image.mp hx with ⟨v, hv, rfl⟩
    have hkv : (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin ℓ) < v :=
      Fin.mk_lt_mk.mpr (by have := Fin.le_def.mp (mem_Ici.mp hv); dsimp at this; omega)
    dsimp [f]; rw [nu_step_gt T ⟨k, Nat.lt_of_succ_lt hk⟩ v hkv]; split_ifs
    · refine mem_image.mpr ⟨⟨v.1 - 1, by omega⟩,
        mem_Ici.mpr (Fin.mk_le_mk.mpr (by have := Fin.lt_def.mp hkv; dsimp at this; omega)), ?_⟩
      dsimp [f]; rw [diag0_def, diag0_def]; dsimp
      have := Fin.lt_def.mp hkv; dsimp at this; omega
    · exact mem_image.mpr ⟨v, mem_Ici.mpr hkv.le, rfl⟩
  have hsub : (Ici r₀).image (fun j ↦ ((T.perm j : ℕ) : ℤ)) ⊆ (Ici r₀).image (f r₀.1) := by
    intro x hx; rcases mem_image.mp hx with ⟨j, hj, rfl⟩
    have hind : ∀ d m, j.1 - m = d → r₀.1 ≤ m → ∀ hm : m ≤ j.1,
        ((T.perm j : ℕ) : ℤ) ∈ (Ici (⟨m, hm.trans_lt j.2⟩ : Fin ℓ)).image (f m) := by
      intro d; induction d with
      | zero =>
        intro m hd _ hm; obtain rfl : m = j.1 := by omega
        rw [T.perm_apply j, TunnelHookCovering.termCol_def, ← TunnelHookCovering.nu_def]
        exact mem_image.mpr ⟨⟨T.termRow j, T.termRow_lt j⟩,
          mem_Ici.mpr (Fin.mk_le_mk.mpr (T.row_le_termRow j)), rfl⟩
      | succ d ih =>
        intro m hd hrm hm; have hlt : m < j.1 := by omega
        exact hstep_sub (Nat.succ_le_of_lt hlt |>.trans_lt j.2)
          (ih (m + 1) (by omega) (by omega) hlt)
    exact hind (j.1 - r₀.1) r₀.1 rfl le_rfl (Fin.le_def.mp (mem_Ici.mp hj))
  have hm := (nu_strictMono_diag T r₀.1 r₀.2.le).1
  have hc1 : ((Ici r₀).image (f r₀.1)).card = (Ici r₀).card :=
    card_image_of_injOn fun u hu v hv heq ↦ by
      rcases lt_trichotomy u v with h | rfl | h
      · exact absurd heq (hm u v (Fin.le_def.mp (mem_Ici.mp hu)) h).ne
      · rfl
      · exact absurd heq.symm (hm v u (Fin.le_def.mp (mem_Ici.mp hv)) h).ne
  have hc2 : ((Ici r₀).image (fun j ↦ ((T.perm j : ℕ) : ℤ))).card = (Ici r₀).card :=
    card_image_of_injective _ fun _ _ h ↦ T.perm.injective (Fin.ext (Int.ofNat.inj h))
  exact (eq_of_subset_of_card_le hsub (by omega)).symm

private lemma thcNonneg_pigeonhole {n : ℕ} {lam : n.Partition} (T : ↥(thcNonneg lam))
    {r₀ u : Fin (partitionToComp lam).length} (hru : r₀ ≤ u) :
    ∃ j : Fin (partitionToComp lam).length, u ≤ j ∧
      ((T.1.perm j : ℕ) : ℤ) ≤ diag0 u.1 (T.1.nu r₀.1 u) := by
  let f (v : Fin (partitionToComp lam).length) : ℤ := diag0 v.1 (T.1.nu r₀.1 v)
  let g (j : Fin (partitionToComp lam).length) : ℤ := ((T.1.perm j : ℕ) : ℤ)
  have hm := (nu_strictMono_diag T.1 r₀.1 r₀.2.le).1
  have hinj_f : Set.InjOn f (Ici r₀ : Set (Fin (partitionToComp lam).length)) :=
    fun x hx y hy heq ↦ by
      rcases lt_trichotomy x y with h | rfl | h
      · exact absurd heq (hm x y (Fin.le_def.mp (mem_Ici.mp hx)) h).ne
      · rfl
      · exact absurd heq.symm (hm y x (Fin.le_def.mp (mem_Ici.mp hy)) h).ne
  have hinj_g : Function.Injective g := fun _ _ h ↦ T.1.perm.injective (Fin.ext (Int.ofNat.inj h))
  let A := (Ici r₀).filter fun j ↦ g j ≤ f u
  have himg : A.image g = (Icc r₀ u).image f := by
    have h1 : A.image g = ((Ici r₀).image g).filter (· ≤ f u) := by rw [filter_image]
    have h2 : ((Icc r₀ u).image f) = ((Ici r₀).image f).filter (· ≤ f u) := by
      rw [filter_image]; congr 1; ext v; simp only [mem_filter, mem_Ici, mem_Icc]
      refine ⟨fun ⟨hrv, hvu⟩ ↦ ⟨hrv, ?_⟩,
        fun ⟨hrv, hle⟩ ↦ ⟨hrv, not_lt.mp fun hlt ↦ not_lt_of_ge hle (hm u v hru hlt)⟩⟩
      rcases eq_or_lt_of_le hvu with rfl | hlt; exacts [le_rfl, (hm v u hrv hlt).le]
    rw [h1, h2, ← image_diag0_eq_image_perm T.1 r₀]
  have hcardA : A.card = u.1 + 1 - r₀.1 := by
    rw [← card_image_of_injective A hinj_g, himg,
      card_image_of_injOn (hinj_f.mono fun _ hx ↦ mem_Ici.mpr (mem_Icc.mp hx).1), Fin.card_Icc]
  have hnotSub : ¬ A ⊆ Ico r₀ u := fun hsub ↦ by
    have := card_le_card hsub; rw [hcardA, Fin.card_Ico] at this; omega
  obtain ⟨j, hjA, hjnot⟩ := Finset.not_subset.mp hnotSub
  exact ⟨j, not_lt.mp fun hlt ↦ hjnot (mem_Ico.mpr ⟨mem_Ici.mp (mem_filter.mp hjA).1, hlt⟩),
    (mem_filter.mp hjA).2⟩

private lemma thcNonneg_nu_le {n : ℕ} {lam : n.Partition} (T : ↥(thcNonneg lam))
    {m : ℕ} {u : Fin (partitionToComp lam).length} (hmu : m ≤ u.1) :
    T.1.nu m u ≤ (ofPartition lam).rowLen u.1 := by
  obtain ⟨j, huj, hgj⟩ := thcNonneg_pigeonhole T (r₀ := ⟨m, hmu.trans_lt u.2⟩) hmu
  have h0 := (mem_thcNonneg_iff lam T.1).mp T.2 j
  rw [T.1.delta_eq j, ptc_val_eq] at h0; rw [diag0_def] at hgj; dsimp at hgj
  have := (ofPartition lam).rowLen_anti u.1 j.1 huj; omega

private lemma thcNonneg_delta_zero_iff {n : ℕ} {lam : n.Partition} (T : ↥(thcNonneg lam))
    (r : Fin (partitionToComp lam).length) :
    T.1.delta r = 0 ↔ T.1.nu r.1 r = (ofPartition lam).rowLen r.1 := by
  refine ⟨fun hd0 ↦ le_antisymm (thcNonneg_nu_le T le_rfl) ?_, fun hnu ↦ ?_⟩
  · obtain ⟨u, hu, hu_eq⟩ := mem_image.mp ((image_diag0_eq_image_perm T.1 r).symm ▸
      mem_image_of_mem (fun j : Fin _ ↦ ((T.1.perm j : ℕ) : ℤ)) (mem_Ici.mpr (le_rfl : r ≤ r)))
    have hle_d : diag0 r.1 (T.1.nu r.1 r) ≤ diag0 u.1 (T.1.nu r.1 u) := by
      rcases eq_or_lt_of_le (mem_Ici.mp hu) with rfl | hlt
      exacts [le_rfl, ((nu_strictMono_diag T.1 r.1 r.2.le).1 r u le_rfl hlt).le]
    rw [T.1.delta_eq r, ptc_val_eq] at hd0
    rw [diag0_def, diag0_def] at hle_d; rw [diag0_def] at hu_eq; omega
  · obtain ⟨j, hrj, hgj⟩ := thcNonneg_pigeonhole T (r₀ := r) le_rfl
    have h0j := (mem_thcNonneg_iff lam T.1).mp T.2 j
    have h0r := (mem_thcNonneg_iff lam T.1).mp T.2 r
    rw [T.1.delta_eq j, ptc_val_eq] at h0j; rw [T.1.delta_eq r, ptc_val_eq] at h0r ⊢
    rw [diag0_def, hnu] at hgj; have := (ofPartition lam).rowLen_anti r.1 j.1 hrj
    obtain rfl : j = r := Fin.ext (by have : r.1 ≤ j.1 := hrj; omega)
    omega

private lemma thcNonneg_termRow_of_delta_zero {n : ℕ} {lam : n.Partition} (T : ↥(thcNonneg lam))
    {r : Fin (partitionToComp lam).length} (hd0 : T.1.delta r = 0) : T.1.termRow r = r.1 := by
  have hleh : lehmerCode T.1.perm r = 0 := by
    rw [lehmerCode_def, card_eq_zero, filter_eq_empty_iff]; intro j _ ⟨hrj, hlt⟩
    have h0j := (mem_thcNonneg_iff lam T.1).mp T.2 j
    have hdr := hd0; rw [T.1.delta_eq r, ptc_val_eq] at hdr; rw [T.1.delta_eq j, ptc_val_eq] at h0j
    have := (ofPartition lam).rowLen_anti r.1 j.1 hrj.le
    have : r.1 < j.1 := hrj; have : (T.1.perm j : ℕ) < (T.1.perm r : ℕ) := hlt; omega
  have h1 := T.1.termRow_sub_eq_lehmerCode r; have h2 := T.1.row_le_termRow r; omega

private def cleanNu {n : ℕ} {lam : n.Partition} (T : ↥(thcNonneg lam)) (m : ℕ)
    (i : Fin (partitionToComp lam).length) : ℕ :=
  if i.1 < m then (ofPartition lam).rowLen i.1 else T.1.nu m i

private lemma cleanNu_anti {n : ℕ} {lam : n.Partition} (T : ↥(thcNonneg lam)) {m : ℕ}
    (hm : m ≤ (partitionToComp lam).length) : Antitone (cleanNu T m) := fun i j hij ↦ by
  dsimp [cleanNu]; have hij_n : i.1 ≤ j.1 := hij
  by_cases hj : j.1 < m
  · simp only [lt_of_le_of_lt hij_n hj, hj, ↓reduceIte]
    exact (ofPartition lam).rowLen_anti _ _ hij_n
  · by_cases hi : i.1 < m
    · simp only [hi, hj, ↓reduceIte]
      exact (thcNonneg_nu_le T (not_lt.mp hj)).trans ((ofPartition lam).rowLen_anti _ _ hij_n)
    · simp only [hi, hj, ↓reduceIte]; exact (nu_strictMono_diag T.1 m hm).2 i j (not_lt.mp hi) hij

private def ydAt {n : ℕ} {lam : n.Partition} (T : ↥(thcNonneg lam)) {m : ℕ}
    (hm : m ≤ (partitionToComp lam).length) : YoungDiagram :=
  YoungDiagram.ofRowLensFin (cleanNu T m) (cleanNu_anti T hm)

private lemma rowLen_ydAt {n : ℕ} {lam : n.Partition} (T : ↥(thcNonneg lam)) {m : ℕ}
    (hm : m ≤ (partitionToComp lam).length) (i : ℕ) :
    (ydAt T hm).rowLen i = if hi : i < (partitionToComp lam).length then
      (if i < m then (ofPartition lam).rowLen i else T.1.nu m ⟨i, hi⟩) else 0 := by
  by_cases hi : i < (partitionToComp lam).length
  · simp only [hi, ↓reduceDIte]; exact YoungDiagram.rowLen_ofRowLensFin _ _ ⟨i, hi⟩
  · simp only [hi, ↓reduceDIte]
    exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (not_lt.mp hi)

private lemma ydAt_zero {n : ℕ} {lam : n.Partition} (T : ↥(thcNonneg lam)) :
    ydAt T (Nat.zero_le _) = ⊥ := by
  ext ⟨i, j⟩; rw [mem_cells, mem_cells, mem_iff_lt_rowLen, rowLen_ydAt]
  simp only [YoungDiagram.notMem_bot, iff_false]
  split_ifs <;> simp_all [TunnelHookCovering.nu_def, nuSeq_zero_eq]

private lemma ydAt_full {n : ℕ} {lam : n.Partition} (T : ↥(thcNonneg lam)) :
    ydAt T le_rfl = ofPartition lam := by
  have hcol : (ofPartition lam).colLen 0 ≤ (partitionToComp lam).length := by
    rw [length_partitionToComp, colLen_zero_ofPartition]
  have hanti : Antitone (fun i : Fin (partitionToComp lam).length ↦ (ofPartition lam).rowLen i.1) :=
    fun _ _ h ↦ (ofPartition lam).rowLen_anti _ _ h
  refine (Eq.trans ?_ (YoungDiagram.ofRowLensFin_rowLen (ofPartition lam) hcol))
  ext ⟨i, j⟩; rw [mem_cells, mem_cells, mem_iff_lt_rowLen, mem_iff_lt_rowLen, rowLen_ydAt]
  by_cases hi : i < (partitionToComp lam).length
  · simp only [hi, ↓reduceDIte, ↓reduceIte, YoungDiagram.rowLen_ofRowLensFin _ hanti ⟨i, hi⟩]
  · simp only [hi, ↓reduceDIte]
    exact (congrArg (j < ·)
      (YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ hanti (not_lt.mp hi)).symm).to_iff

private lemma ydAt_step_zero {n : ℕ} {lam : n.Partition} (T : ↥(thcNonneg lam))
    {r : Fin (partitionToComp lam).length} (hd0 : T.1.delta r = 0) :
    ydAt T r.2 = ydAt T r.2.le := by
  have hnu := (thcNonneg_delta_zero_iff T r).mp hd0
  have htr := thcNonneg_termRow_of_delta_zero T hd0
  ext ⟨i, j⟩
  rw [mem_cells, mem_cells, mem_iff_lt_rowLen, mem_iff_lt_rowLen, rowLen_ydAt, rowLen_ydAt]
  by_cases hi : i < (partitionToComp lam).length
  · simp only [hi, ↓reduceDIte]; rcases lt_trichotomy i r.1 with hlt | rfl | hgt
    · simp only [hlt, Nat.lt_succ_of_lt hlt, ↓reduceIte]
    · simp only [Nat.lt_succ_self, lt_irrefl, ↓reduceIte]
      exact (congrArg (j < ·) (by simpa using hnu.symm)).to_iff
    · simp only [show ¬ i < r.1 + 1 by omega, show ¬ i < r.1 by omega, ↓reduceIte]
      rw [nu_step_gt T.1 r ⟨i, hi⟩ hgt]; simp [show ¬ i ≤ T.1.termRow r by omega]
  · simp only [hi, ↓reduceDIte]

private lemma ydAt_step_pos {n : ℕ} {lam : n.Partition} (T : ↥(thcNonneg lam))
    {r : Fin (partitionToComp lam).length} (hd : 0 < T.1.delta r) :
    (ydAt T r.2).IsRimHook (ydAt T r.2.le) ∧
      T.1.hookCells r = (ydAt T r.2).cells \ (ydAt T r.2.le).cells ∧
      (ydAt T r.2).rimHookRows (ydAt T r.2.le) = Icc r.1 (T.1.termRow r) := by
  let ν₁ := ydAt T r.2.le; let ν₂ := ydAt T r.2
  have hlt_r : T.1.nu r.1 r < (ofPartition lam).rowLen r.1 :=
    lt_of_le_of_ne (thcNonneg_nu_le T le_rfl) (mt (thcNonneg_delta_zero_iff T r).mpr hd.ne')
  have hrow_bounds (i : ℕ) : ν₁.rowLen i ≤ ν₂.rowLen i ∧
      (ν₁.rowLen i < ν₂.rowLen i ↔ r.1 ≤ i ∧ i ≤ T.1.termRow r) := by
    simp only [ν₁, ν₂, rowLen_ydAt]; by_cases hi : i < (partitionToComp lam).length
    · simp only [hi, ↓reduceDIte]; rcases lt_trichotomy i r.1 with hlt | rfl | hgt
      · simp only [hlt, Nat.lt_succ_of_lt hlt, ↓reduceIte, le_rfl, lt_irrefl, false_iff, true_and]
        omega
      · simp only [lt_irrefl, Nat.lt_succ_self, ↓reduceIte,
          show (⟨r.1, hi⟩ : Fin _) = r from Fin.ext rfl]
        exact ⟨hlt_r.le, ⟨fun _ ↦ ⟨le_rfl, T.1.row_le_termRow r⟩, fun _ ↦ hlt_r⟩⟩
      · simp only [show ¬ i < r.1 by omega, show ¬ i < r.1 + 1 by omega, ↓reduceIte,
          nu_step_gt T.1 r ⟨i, hi⟩ hgt]
        split_ifs with htr
        · have := (nu_strictMono_diag T.1 r.1 r.2.le).2 ⟨i - 1, by omega⟩ ⟨i, hi⟩
            (by dsimp; omega) (Nat.sub_le _ 1)
          exact ⟨by omega, ⟨fun _ ↦ ⟨hgt.le, htr⟩, fun _ ↦ by omega⟩⟩
        · simp only [le_rfl, lt_irrefl, false_iff, true_and]; omega
    · simp only [hi, ↓reduceDIte, le_rfl, lt_irrefl, false_iff, true_and]
      have := T.1.termRow_lt r; omega
  have hrow_diff (i : ℕ) : (ν₁.rowLen i < ν₂.rowLen i) ↔ (r.1 ≤ i ∧ i ≤ T.1.termRow r) :=
    (hrow_bounds i).2
  have hle : ν₁ ≤ ν₂ := fun ⟨i, j⟩ h ↦
    (mem_iff_lt_rowLen.mpr ((mem_iff_lt_rowLen.mp h).trans_le (hrow_bounds i).1))
  have hsucc (i : ℕ) (hi1 : ν₁.rowLen i < ν₂.rowLen i)
      (hi2 : ν₁.rowLen (i + 1) < ν₂.rowLen (i + 1)) : ν₂.rowLen (i + 1) = ν₁.rowLen i + 1 := by
    have h1 := (hrow_diff i).mp hi1
    have h2 := (hrow_diff (i + 1)).mp hi2
    have hi_lt : i + 1 < (partitionToComp lam).length := h2.2.trans_lt (T.1.termRow_lt r)
    have hstep := nu_step_gt T.1 r ⟨i + 1, hi_lt⟩ (Fin.mk_lt_mk.mpr (by omega))
    simp only [h2.2, ↓reduceIte] at hstep
    have hr1 : ν₂.rowLen (i + 1) = T.1.nu (r.1 + 1) ⟨i + 1, hi_lt⟩ := by
      simp only [ν₂, rowLen_ydAt, hi_lt, ↓reduceDIte, show ¬ i + 1 < r.1 + 1 by omega, ↓reduceIte]
    have hr2 : ν₁.rowLen i = T.1.nu r.1 ⟨i, Nat.lt_of_succ_lt hi_lt⟩ := by
      simp only [ν₁, rowLen_ydAt, Nat.lt_of_succ_lt hi_lt, ↓reduceDIte,
        show ¬ i < r.1 by omega, ↓reduceIte]
    rw [hr1, hr2]; exact hstep
  refine ⟨⟨hle, show ν₁ ≠ ν₂ from fun heq ↦
        lt_irrefl _ (heq ▸ (hrow_diff r.1).mpr ⟨le_rfl, T.1.row_le_termRow r⟩),
      (Set.ext fun i ↦ hrow_diff i : {i | ν₁.rowLen i < ν₂.rowLen i} = Set.Icc r.1 _) ▸
        Set.ordConnected_Icc, hsucc⟩,
    ?_, by ext i; rw [YoungDiagram.mem_rimHookRows, mem_Icc]; exact hrow_diff i⟩
  ext ⟨x, y⟩
  rw [mem_hookCells_iff_of_lt T.1 (by rw [ptc_val_eq]; exact Int.ofNat_lt.mpr hlt_r)]
  simp only [mem_sdiff, mem_cells, mem_iff_lt_rowLen, not_lt, rowLen_ydAt, ptc_val_eq]
  by_cases hx : x < (partitionToComp lam).length
  · simp only [hx, ↓reduceDIte, exists_true_left]
    rcases lt_trichotomy x r.1 with hlt | rfl | hgt
    · simp only [hlt, Nat.lt_succ_of_lt hlt, ↓reduceIte, hlt.ne, false_and, not_lt.mpr hlt.le,
        false_or]
      exact ⟨False.elim, fun ⟨h1, h2⟩ ↦ absurd h1 (not_lt.mpr h2)⟩
    · simp only [lt_irrefl, Nat.lt_succ_self, ↓reduceIte, true_and, false_and, or_false]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by omega, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, by omega⟩⟩
    · simp only [show ¬ x < r.1 by omega, show ¬ x < r.1 + 1 by omega, ↓reduceIte, hgt.ne',
        false_and, hgt, true_and, false_or, nu_step_gt T.1 r ⟨x, hx⟩ hgt]
      split_ifs with hxp
      · simp only [hxp, true_and]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by omega, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, by omega⟩⟩
      · simp only [hxp, false_and, false_iff]; omega
  · simp only [hx, ↓reduceDIte, not_lt_zero]
    exact ⟨fun ⟨h, _⟩ ↦ ⟨h, Nat.zero_le _⟩, fun ⟨h, _⟩ ↦ False.elim h⟩

private lemma thcHook_spec {n : ℕ} {lam : n.Partition} (T : ↥(thcNonneg lam))
    {r : Fin (partitionToComp lam).length} (hd : 0 < T.1.delta r) :
    IsRimHookCells (T.1.hookCells r) ∧ initRow (T.1.hookCells r) = r.1 ∧
      termRow (T.1.hookCells r) = T.1.termRow r ∧
      initCol (T.1.hookCells r) = (ofPartition lam).rowLen r.1 - 1 ∧
      termCol (T.1.hookCells r) = (ydAt T r.2.le).rowLen (T.1.termRow r) := by
  obtain ⟨hrim, hEq, hrows⟩ := ydAt_step_pos T hd
  have hs := isRimHook_sdiff_spec hrim (T.1.row_le_termRow r) hrows; rw [← hEq] at hs
  have hrow_r : (ydAt T r.2).rowLen r.1 = (ofPartition lam).rowLen r.1 := by
    rw [rowLen_ydAt]; simp only [r.2, ↓reduceDIte, Nat.lt_succ_self, ↓reduceIte]
  exact ⟨hs.1, hs.2.1, hs.2.2.1, hrow_r ▸ hs.2.2.2.1, hs.2.2.2.2⟩

private lemma ydAt_mono {n : ℕ} {lam : n.Partition} (T : ↥(thcNonneg lam)) {m₁ m₂ : ℕ}
    (h12 : m₁ ≤ m₂) (hm₂ : m₂ ≤ (partitionToComp lam).length) :
    ydAt T (h12.trans hm₂) ≤ ydAt T hm₂ := by
  induction m₂, h12 using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    let r : Fin (partitionToComp lam).length := ⟨m, hm₂⟩; refine (ih r.2.le).trans ?_
    rcases eq_or_lt_of_le ((mem_thcNonneg_iff lam T.1).mp T.2 r) with hd0 | hd_pos
    exacts [(ydAt_step_zero T hd0.symm).symm.le, (ydAt_step_pos T hd_pos).1.le]

/-- View `T ∈ thcNonneg lam` as a `RimHookTableau` by keeping the tunnel hooks with `0 < T.delta i`.
-/
def thcToRimHookTableau {n : ℕ} (lam : n.Partition) :
    ↥(thcNonneg lam) ↪ RimHookTableau (ofPartition lam) where
  toFun T :=
    let P := Finset.univ.filter fun r : Fin (partitionToComp lam).length ↦ 0 < T.1.delta r
    { blocks := P.image T.1.hookCells
      isRimHook := fun g hg ↦ by
        obtain ⟨r, hr, rfl⟩ := mem_image.mp hg; exact (thcHook_spec T (mem_filter.mp hr).2).1
      disjoint := fun g₁ hg₁ g₂ hg₂ hne ↦ by
        obtain ⟨r₁, hr₁, rfl⟩ := mem_image.mp hg₁; obtain ⟨r₂, hr₂, rfl⟩ := mem_image.mp hg₂
        have hlt_disj {a b : Fin (partitionToComp lam).length} (ha : a ∈ P) (hb : b ∈ P)
            (hlt : a < b) : Disjoint (T.1.hookCells a) (T.1.hookCells b) := by
          rw [(ydAt_step_pos T (mem_filter.mp ha).2).2.1,
            (ydAt_step_pos T (mem_filter.mp hb).2).2.1, disjoint_left]
          exact fun c hc₁ hc₂ ↦ (mem_sdiff.mp hc₂).2
            (YoungDiagram.cells_subset_iff.mpr (ydAt_mono T hlt b.2.le) (mem_sdiff.mp hc₁).1)
        rcases lt_or_gt_of_ne (fun h ↦ hne (congrArg T.1.hookCells h)) with hlt | hgt
        exacts [hlt_disj hr₁ hr₂ hlt, (hlt_disj hr₂ hr₁ hgt).symm]
      cover := by
        rw [show (P.image T.1.hookCells).biUnion id = P.biUnion T.1.hookCells by
          ext c; simp [mem_biUnion]]
        have hind : ∀ k : ℕ, ∀ hk : k ≤ (partitionToComp lam).length,
            ((P.filter fun r ↦ r.1 < k).biUnion T.1.hookCells) = (ydAt T hk).cells := by
          intro k; induction k with
          | zero => intro hk; simp [ydAt_zero T]
          | succ k ih =>
            intro hk; let r : Fin (partitionToComp lam).length := ⟨k, hk⟩
            by_cases hd : 0 < T.1.delta r
            · have hsplit :
                  P.filter (fun x ↦ x.1 < k + 1) = insert r (P.filter fun x ↦ x.1 < k) := by
                ext x; simp only [P, mem_filter, mem_univ, true_and, mem_insert]
                refine ⟨fun ⟨hx, hlt⟩ ↦ ?_, fun h ↦ h.elim (fun e ↦ e ▸ ⟨hd, Nat.lt_succ_self k⟩)
                  fun ⟨hx, hlt⟩ ↦ ⟨hx, Nat.lt_succ_of_lt hlt⟩⟩
                rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with heq | hlt'
                exacts [Or.inl (Fin.ext heq), Or.inr ⟨hx, hlt'⟩]
              rw [hsplit, biUnion_insert, ih r.2.le, (ydAt_step_pos T hd).2.1,
                sdiff_union_self_eq_union, union_eq_left]
              exact YoungDiagram.cells_subset_iff.mpr (ydAt_step_pos T hd).1.le
            · have hd0 : T.1.delta r = 0 :=
                le_antisymm (not_lt.mp hd) ((mem_thcNonneg_iff lam T.1).mp T.2 r)
              have hsame : P.filter (fun x ↦ x.1 < k + 1) = P.filter (fun x ↦ x.1 < k) := by
                ext x; simp only [P, mem_filter, mem_univ, true_and]
                exact ⟨fun ⟨hx, hlt⟩ ↦ ⟨hx, lt_of_le_of_ne (Nat.le_of_lt_succ hlt) fun heq ↦
                    hd ((Fin.ext heq : x = r) ▸ hx)⟩,
                  fun ⟨hx, hlt⟩ ↦ ⟨hx, Nat.lt_succ_of_lt hlt⟩⟩
              rw [hsame, ih r.2.le, ydAt_step_zero T hd0]
        have hfull := hind (partitionToComp lam).length le_rfl
        rw [filter_eq_self.mpr fun r _ ↦ r.2, ydAt_full T] at hfull; exact hfull }
  inj' T₁ T₂ hEq := by
    have hblk := congrArg RimHookTableau.blocks hEq; dsimp only at hblk
    refine Subtype.ext (TunnelHookCovering.ext (funext fun r ↦ ?_))
    by_cases hd₁ : 0 < T₁.1.delta r
    · obtain ⟨s, hs, hce⟩ :=
        mem_image.mp (hblk ▸ mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ r, hd₁⟩))
      have hs₁ := thcHook_spec T₁ hd₁; have hs₂ := thcHook_spec T₂ (mem_filter.mp hs).2
      obtain rfl : r = s := Fin.ext (by rw [← hs₁.2.1, ← hce, hs₂.2.1])
      rw [← hs₁.2.2.1, ← hce, hs₂.2.2.1]
    · have hd₁0 : T₁.1.delta r = 0 :=
        le_antisymm (not_lt.mp hd₁) ((mem_thcNonneg_iff lam T₁.1).mp T₁.2 r)
      have hd₂ : ¬ 0 < T₂.1.delta r := fun hd₂_pos ↦ by
        obtain ⟨s, hs, hce⟩ := mem_image.mp
          (hblk.symm ▸ mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ r, hd₂_pos⟩))
        have hs₂ := thcHook_spec T₂ hd₂_pos; have hs₁ := thcHook_spec T₁ (mem_filter.mp hs).2
        obtain rfl : s = r := Fin.ext (by rw [← hs₁.2.1, hce, hs₂.2.1])
        exact hd₁ (mem_filter.mp hs).2
      rw [thcNonneg_termRow_of_delta_zero T₁ hd₁0, thcNonneg_termRow_of_delta_zero T₂
        (le_antisymm (not_lt.mp hd₂) ((mem_thcNonneg_iff lam T₂.1).mp T₂.2 r))]

@[simp] theorem thcToRimHookTableau_blocks {n : ℕ} (lam : n.Partition) (T : ↥(thcNonneg lam)) :
    (thcToRimHookTableau lam T).blocks =
      (Finset.univ.filter fun r : Fin (partitionToComp lam).length ↦ 0 < T.1.delta r).image
        T.1.hookCells := rfl

private lemma rht_block_intervals {μ : YoungDiagram} (R : RimHookTableau μ)
    (hend : ∀ g ∈ R.blocks, initCol g + 1 = μ.rowLen (initRow g)) {g : Finset (ℕ × ℕ)}
    (hg : g ∈ R.blocks) :
    ∃ L U : ℕ → ℕ, (∀ i c, (i, c) ∈ g ↔ L i ≤ c ∧ c < U i) ∧
      (∀ i, L i < U i ↔ initRow g ≤ i ∧ i ≤ termRow g) ∧
      U (initRow g) = μ.rowLen (initRow g) ∧ L (termRow g) = termCol g ∧
      (∀ i, initRow g ≤ i → i < termRow g → U (i + 1) = L i + 1) := by
  obtain ⟨α, β, hrim, rfl⟩ := R.isRimHook g hg
  obtain ⟨a, b, hab, hrows⟩ := hrim.exists_rimHookRows_eq_Icc
  have hs := isRimHook_sdiff_spec hrim hab hrows
  refine ⟨β.rowLen, α.rowLen, fun _ _ ↦ by simp [mem_cells, mem_iff_lt_rowLen, and_comm],
    fun i ↦ by rw [← YoungDiagram.mem_rimHookRows, hrows, mem_Icc, hs.2.1, hs.2.2.1], ?_,
    hs.2.2.2.2.symm ▸ hs.2.2.1 ▸ rfl, fun i hi1 hi2 ↦ by
      rw [hs.2.1] at hi1; rw [hs.2.2.1] at hi2
      exact hrim.rowLen_succ i (YoungDiagram.rowLen_lt_of_rimHookRows_eq_Icc hrows hi1 hi2.le)
        (YoungDiagram.rowLen_lt_of_rimHookRows_eq_Icc hrows (by omega) hi2)⟩
  have h1 := hend _ hg; have := YoungDiagram.rowLen_lt_of_rimHookRows_eq_Icc hrows le_rfl hab
  rw [hs.2.1, hs.2.2.2.1] at h1; rw [hs.2.1]; omega

private lemma rht_blocks_row_sep {μ : YoungDiagram} (R : RimHookTableau μ)
    {g g' : Finset (ℕ × ℕ)} (hg : g ∈ R.blocks) (hg' : g' ∈ R.blocks)
    (hlt_init : initRow g < initRow g')
    {L U L' U' : ℕ → ℕ}
    (hm : ∀ i c, (i, c) ∈ g ↔ L i ≤ c ∧ c < U i) (hm' : ∀ i c, (i, c) ∈ g' ↔ L' i ≤ c ∧ c < U' i)
    (hb : ∀ i, L i < U i ↔ initRow g ≤ i ∧ i ≤ termRow g)
    (hs : ∀ i, initRow g ≤ i → i < termRow g → U (i + 1) = L i + 1)
    (hs' : ∀ i, initRow g' ≤ i → i < termRow g' → U' (i + 1) = L' i + 1)
    (hu' : U' (initRow g') = μ.rowLen (initRow g'))
    {i : ℕ} (hi_g : i ≤ termRow g) (hi_g' : initRow g' ≤ i) (hi_tr' : i ≤ termRow g') :
    U i ≤ L' i := by
  have hdisj := R.disjoint hg hg' fun e ↦ hlt_init.ne (congrArg initRow e)
  have hsub : g ⊆ μ.cells := fun _ hc ↦ R.cover ▸ mem_biUnion.mpr ⟨g, hg, hc⟩
  induction i, hi_g' using Nat.le_induction with
  | base =>
    have := (hb _).mpr ⟨hlt_init.le, hi_g⟩
    have := mem_iff_lt_rowLen.mp ((mem_cells _).mp (hsub
      ((hm (initRow g') (U (initRow g') - 1)).mpr ⟨by omega, by omega⟩)))
    by_contra hlt'; let c := max (L (initRow g')) (L' (initRow g'))
    exact disjoint_left.mp hdisj ((hm _ c).mpr ⟨le_max_left _ _, by omega⟩)
      ((hm' _ c).mpr ⟨le_max_right _ _, by rw [hu']; omega⟩)
  | succ m hm_ge ih =>
    have := ih (by omega) (by omega); have := (hb m).mpr ⟨by omega, by omega⟩
    have := (hb (m + 1)).mpr ⟨by omega, hi_g⟩
    have := hs m (by omega) (by omega); have := hs' m hm_ge (by omega)
    by_contra hlt'; let c := max (L (m + 1)) (L' (m + 1))
    exact disjoint_left.mp hdisj ((hm _ c).mpr ⟨le_max_left _ _, by omega⟩)
      ((hm' _ c).mpr ⟨le_max_right _ _, by omega⟩)

private lemma rowLen_pos_of_lt_parts {n : ℕ} (lam : n.Partition) {r : ℕ}
    (hr : r < (partitionToComp lam).length) : 0 < (ofPartition lam).rowLen r :=
  (Nat.zero_le _).trans_lt (mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr
    (by rw [colLen_zero_ofPartition, ← length_partitionToComp]; exact hr)))

/-- Characterization of `Set.range (thcToRimHookTableau lam)`: a rim hook tableau of `λ` comes from
`thcNonneg lam` iff every block has initial cell at the end of its row. -/
theorem mem_range_thcToRimHookTableau_iff {n : ℕ} (lam : n.Partition)
    (R : RimHookTableau (ofPartition lam)) :
    R ∈ Set.range (thcToRimHookTableau lam) ↔
      ∀ g ∈ R.blocks, initCol g + 1 = (ofPartition lam).rowLen (initRow g) := by
  let μ := ofPartition lam; let ℓ := (partitionToComp lam).length
  refine ⟨fun ⟨T, hT⟩ g hg ↦ ?_, fun hend ↦ ?_⟩
  · subst hT; obtain ⟨r, hr, rfl⟩ := mem_image.mp (thcToRimHookTableau_blocks lam T ▸ hg)
    have hs := thcHook_spec T (mem_filter.mp hr).2
    have hlt_r := rowLen_pos_of_lt_parts lam r.2
    rw [hs.2.1, hs.2.2.2.1]; omega
  · have hsub_μ {g : Finset (ℕ × ℕ)} (hg : g ∈ R.blocks) : g ⊆ μ.cells :=
      fun _ hc ↦ R.cover ▸ mem_biUnion.mpr ⟨g, hg, hc⟩
    have htr_lt {g : Finset (ℕ × ℕ)} (hg : g ∈ R.blocks) : termRow g < ℓ := by
      have hm := (mem_cells _).mp (hsub_μ hg (termCell_mem (R.isRimHook g hg)))
      have := YoungDiagram.lt_colLen_zero_of_mem hm
      rwa [colLen_zero_ofPartition, ← length_partitionToComp] at this
    have hinj_init : Set.InjOn initRow (R.blocks : Set (Finset (ℕ × ℕ))) := fun g₁ hg₁ g₂ hg₂ hir ↦
      by_contra fun hne ↦ by
        have h1 := hend g₁ hg₁; have h2 := hend g₂ hg₂; rw [hir] at h1
        have hic : initCol g₁ = initCol g₂ := by omega
        exact disjoint_left.mp (R.disjoint hg₁ hg₂ hne) (initCell_mem (R.isRimHook g₁ hg₁))
          ((Prod.ext hir hic : initCell g₁ = initCell g₂) ▸ initCell_mem (R.isRimHook g₂ hg₂))
    let S (r : Fin ℓ) := R.blocks.filter fun g ↦ initRow g = r.1
    have hS_eq {r : Fin ℓ} {g : Finset (ℕ × ℕ)} (hg : g ∈ S r) : S r = {g} :=
      eq_singleton_iff_unique_mem.mpr ⟨hg, fun g' hg' ↦ hinj_init (mem_filter.mp hg').1
        (mem_filter.mp hg).1 ((mem_filter.mp hg').2.trans (mem_filter.mp hg).2.symm)⟩
    let tr (r : Fin ℓ) : ℕ := if h : (S r).Nonempty then ∑ g ∈ S r, termRow g else r.1
    let T₀ : THC (partitionToComp lam) := ⟨tr, fun r ↦ by
      dsimp [tr]; split_ifs with hne
      · obtain ⟨g, hg⟩ := hne; rw [hS_eq hg, sum_singleton, ← (mem_filter.mp hg).2]
        exact initRow_le_fst (termCell_mem (R.isRimHook g (mem_filter.mp hg).1))
      · exact le_rfl, fun r ↦ by
      dsimp [tr]; split_ifs with hne
      · obtain ⟨g, hg⟩ := hne; rw [hS_eq hg, sum_singleton]; exact htr_lt (mem_filter.mp hg).1
      · exact r.2, fun _ ↦ (isTerminalCell_iff _ _ _ _).mpr rfl⟩
    let Uset (k : ℕ) : Finset (ℕ × ℕ) := (R.blocks.filter fun g ↦ initRow g < k).biUnion id
    have hmain : ∀ k ≤ ℓ, (∀ i < k, ∀ c, (i, c) ∈ Uset k ↔ c < μ.rowLen i) ∧
        (∀ i : Fin ℓ, k ≤ i.1 → T₀.nu k i ≤ μ.rowLen i.1 ∧ ∀ c, (i.1, c) ∈ Uset k ↔ c < T₀.nu k i) ∧
        (∀ r : Fin ℓ, r.1 < k → 0 ≤ T₀.delta r ∧
          ((0 < T₀.delta r ∧ S r = {T₀.hookCells r}) ∨ (T₀.delta r = 0 ∧ S r = ∅))) := by
      intro k; induction k with
      | zero =>
        intro _; refine ⟨fun _ hi ↦ absurd hi (Nat.not_lt_zero _), fun _ _ ↦ ⟨Nat.zero_le _, fun _ ↦
          by simp [Uset, TunnelHookCovering.nu_def, nuSeq_zero_eq]⟩,
          fun _ hr ↦ absurd hr (Nat.not_lt_zero _)⟩
      | succ k ih =>
        intro hk; let r : Fin ℓ := ⟨k, hk⟩
        obtain ⟨hcov_lt, hcov_ge, hprev⟩ := ih r.2.le; have hr_cov := hcov_ge r le_rfl
        have hsplit : Uset (k + 1) = Uset k ∪ (S r).biUnion id := by
          ext c; simp only [Uset, S, mem_biUnion, mem_filter, mem_union, id_eq]
          refine ⟨fun ⟨g, ⟨hg, hlt⟩, hcg⟩ ↦ ?_, fun h ↦ h.elim
            (fun ⟨g, ⟨hg, hlt⟩, hcg⟩ ↦ ⟨g, ⟨hg, Nat.lt_succ_of_lt hlt⟩, hcg⟩)
            fun ⟨g, ⟨hg, heq⟩, hcg⟩ ↦ ⟨g, ⟨hg, by dsimp [r] at heq; omega⟩, hcg⟩⟩
          rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with heq | hlt'
          exacts [Or.inr ⟨g, ⟨hg, heq⟩, hcg⟩, Or.inl ⟨g, ⟨hg, hlt'⟩, hcg⟩]
        rcases eq_or_lt_of_le hr_cov.1 with hnu_eq | hnu_lt
        · have hS_emp : S r = ∅ := eq_empty_iff_forall_notMem.mpr fun g hg ↦ by
            have hgB := (mem_filter.mp hg).1; have hir := (mem_filter.mp hg).2
            have hic_lt : initCol g < T₀.nu k r := by
              have := hend g hgB; rw [hir, ← hnu_eq] at this; omega
            obtain ⟨g₀, hg₀, hcg₀⟩ := mem_biUnion.mp ((hr_cov.2 (initCol g)).mpr hic_lt)
            exact disjoint_left.mp (R.disjoint (mem_filter.mp hg₀).1 hgB fun e ↦ by
                have h1 := (mem_filter.mp hg₀).2; rw [e, hir] at h1; dsimp [r] at h1; omega)
              hcg₀ (hir ▸ initCell_mem (R.isRimHook g hgB))
          have htr_r : T₀.termRow r = r.1 := by simp [T₀, tr, hS_emp]
          have hd0 : T₀.delta r = 0 := by
            rw [T₀.delta_eq r, ptc_val_eq, T₀.perm_apply r, diag0_def,
              TunnelHookCovering.termCol_def, ← TunnelHookCovering.nu_def,
              congrArg (T₀.nu k) (Fin.ext htr_r : (⟨T₀.termRow r, T₀.termRow_lt r⟩ : Fin ℓ) = r),
              htr_r, hnu_eq]; dsimp [μ]; omega
          have hU_eq : Uset (k + 1) = Uset k := by rw [hsplit, hS_emp]; simp
          refine ⟨fun i hi c ↦ ?_, fun i hi ↦ ?_, fun s hs ↦ ?_⟩
          · rw [hU_eq]; rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
            exacts [hnu_eq ▸ hr_cov.2 c, hcov_lt i hlt c]
          · have hgt : r < i := Fin.mk_lt_mk.mpr hi
            have hnu_i : T₀.nu (k + 1) i = T₀.nu k i := by
              change T₀.nu (r.1 + 1) i = T₀.nu r.1 i
              rw [nu_step_gt T₀ r i hgt]; simp [show ¬ i.1 ≤ T₀.termRow r by omega]
            rw [hU_eq, hnu_i]; exact hcov_ge i hgt.le
          · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hs) with heq | hlt
            · obtain rfl : s = r := Fin.ext heq; exact ⟨hd0.symm.le, Or.inr ⟨hd0, hS_emp⟩⟩
            · exact hprev s hlt
        · obtain ⟨g, hgB, hcg⟩ :=
            mem_biUnion.mp (R.cover ▸ (mem_cells _).mpr (mem_iff_lt_rowLen.mpr hnu_lt))
          have hir_eq : initRow g = r.1 := le_antisymm (initRow_le_fst hcg)
            (not_lt.mp fun hlt ↦ lt_irrefl _ ((hr_cov.2 _).mp
              (mem_biUnion.mpr ⟨g, mem_filter.mpr ⟨hgB, hlt⟩, hcg⟩)))
          have hgS : g ∈ S r := mem_filter.mpr ⟨hgB, hir_eq⟩; have hS_g : S r = {g} := hS_eq hgS
          have htr_r : T₀.termRow r = termRow g := by
            change tr r = termRow g; dsimp [tr]; split_ifs with hne
            exacts [by rw [hS_g, sum_singleton], absurd ⟨g, hgS⟩ hne]
          obtain ⟨L, U, hm_g, hb_g, hu_g, hl_tr, hs_g⟩ := rht_block_intervals R hend hgB
          have hdisj_Uk : Disjoint (Uset k) g := disjoint_left.mpr fun x hxU hxg ↦ by
            obtain ⟨g₀, hg₀, hxg₀⟩ := mem_biUnion.mp hxU
            exact disjoint_left.mp (R.disjoint (mem_filter.mp hg₀).1 hgB fun e ↦ by
              have h1 := (mem_filter.mp hg₀).2; rw [e, hir_eq] at h1
              dsimp [r] at h1; omega) hxg₀ hxg
          have hrow_L : ∀ i : Fin ℓ, r.1 ≤ i.1 → i.1 ≤ termRow g → L i.1 = T₀.nu k i :=
            fun i hri hitr ↦ by
              have hge : T₀.nu k i ≤ L i.1 := not_lt.mp fun hlt ↦ disjoint_left.mp hdisj_Uk
                ((hcov_ge i hri).2 (L i.1) |>.mpr hlt)
                ((hm_g i.1 (L i.1)).mpr ⟨le_rfl, (hb_g i.1).mpr ⟨hir_eq ▸ hri, hitr⟩⟩)
              refine le_antisymm (not_lt.mp fun hlt ↦ ?_) hge
              have hlu := (hb_g i.1).mpr ⟨hir_eq ▸ hri, hitr⟩
              have := mem_iff_lt_rowLen.mp ((mem_cells _).mp (hsub_μ hgB
                ((hm_g i.1 (U i.1 - 1)).mpr ⟨by omega, by omega⟩)))
              obtain ⟨g', hg'B, hcg'⟩ := mem_biUnion.mp (R.cover ▸ (mem_cells _).mpr
                (mem_iff_lt_rowLen.mpr (by omega : T₀.nu k i < μ.rowLen i.1)))
              have hng'U : ¬ initRow g' < k := fun hlt' ↦ lt_irrefl _ ((hcov_ge i hri).2 _ |>.mp
                (mem_biUnion.mpr ⟨g', mem_filter.mpr ⟨hg'B, hlt'⟩, hcg'⟩))
              have hne_g : g' ≠ g := fun e ↦ by
                rw [e] at hcg'; have := (hm_g i.1 _).mp hcg'; omega
              have hlt_init : initRow g < initRow g' := by
                rw [hir_eq]; exact lt_of_le_of_ne (not_lt.mp hng'U) fun heq ↦
                  hne_g (hinj_init hg'B hgB (heq.symm.trans hir_eq.symm))
              obtain ⟨L', U', hm', _, hu', _, hs'⟩ := rht_block_intervals R hend hg'B
              have := rht_blocks_row_sep R hgB hg'B hlt_init hm_g hm' hb_g hs_g hs' hu' hitr
                (initRow_le_fst hcg') (fst_le_termRow hcg')
              have := (hm' i.1 _).mp hcg'; omega
          have hrow_U_step (x : ℕ) (hx_gt : r.1 < x) (hx_le : x ≤ T₀.termRow r)
              (hxℓ : x < ℓ) : U x = T₀.nu k ⟨x - 1, by omega⟩ + 1 := by
            have hxk : k < x := hx_gt
            have hUx := hs_g (x - 1) (by rw [hir_eq]; dsimp [r]; omega) (by rw [← htr_r]; omega)
            have hLp := hrow_L ⟨x - 1, by omega⟩ (by dsimp [r]; omega)
              (by rw [← htr_r]; dsimp; omega)
            rw [Nat.sub_add_cancel (by omega)] at hUx; rw [hUx]; dsimp at hLp; rw [hLp]
          have hUr : U r.1 = μ.rowLen r.1 := hir_eq ▸ hu_g
          have hLr := hrow_L r le_rfl (htr_r ▸ T₀.row_le_termRow r)
          have hg_eq_hc : g = T₀.hookCells r := by
            ext ⟨x, y⟩
            rw [mem_hookCells_iff_of_lt T₀ (by rw [ptc_val_eq]; exact Int.ofNat_lt.mpr hnu_lt),
              hm_g x y, ptc_val_eq]
            refine ⟨fun hxy ↦ ?_, fun ⟨hx, h⟩ ↦ ?_⟩
            · have hmem_x := (hb_g x).mp (hxy.1.trans_lt hxy.2)
              have hx_lt : x < ℓ := hmem_x.2.trans_lt (htr_lt hgB); refine ⟨hx_lt, ?_⟩
              rcases eq_or_lt_of_le (hir_eq ▸ hmem_x.1) with rfl | hrx
              · left; dsimp only [r] at *; rw [hLr, hUr] at hxy
                exact ⟨rfl, hxy.1, Int.ofNat_lt.mpr hxy.2⟩
              · right; have hxp : x ≤ T₀.termRow r := htr_r ▸ hmem_x.2
                have hLx := hrow_L ⟨x, hx_lt⟩ hrx.le (htr_r ▸ hxp)
                have hUx := hrow_U_step x hrx hxp hx_lt
                dsimp only [r] at *; dsimp at hLx; rw [hUx, hLx] at hxy
                exact ⟨hrx, hxp, hxy.1, Nat.lt_succ_iff.mp hxy.2⟩
            · rcases h with ⟨rfl, h1, h2⟩ | ⟨hrx, hxp, h1, h2⟩
              · rw [hLr, hUr]; exact ⟨h1, Int.ofNat_lt.mp h2⟩
              · have hLx := hrow_L ⟨x, hx⟩ hrx.le (htr_r ▸ hxp)
                have hUx := hrow_U_step x hrx hxp hx
                dsimp only [r] at *; dsimp at hLx; rw [hUx, hLx]; exact ⟨h1, by omega⟩
          have hd_pos : 0 < T₀.delta r := by
            have hcard := card_isRimHookCells (R.isRimHook g hgB)
            have : 0 < (g.card : ℤ) :=
              Nat.cast_pos.mpr (nonempty_of_isRimHookCells (R.isRimHook g hgB)).card_pos
            have hic : initCol g = μ.rowLen r.1 - 1 := by
              have := hend g hgB; rw [hir_eq] at this; dsimp [μ] at this ⊢; omega
            have htc : termCol g = T₀.nu k ⟨T₀.termRow r, T₀.termRow_lt r⟩ := by
              rw [← hl_tr]; simpa [htr_r] using
                hrow_L ⟨T₀.termRow r, T₀.termRow_lt r⟩ (T₀.row_le_termRow r) (le_of_eq htr_r)
            rw [T₀.delta_eq r, ptc_val_eq, T₀.perm_apply r, diag0_def,
              TunnelHookCovering.termCol_def, ← TunnelHookCovering.nu_def, ← htc, htr_r]
            have htd : termDiag g = (termRow g : ℤ) - (termCol g : ℤ) := rfl
            have hid : initDiag g = (initRow g : ℤ) - (initCol g : ℤ) := rfl
            rw [htd, hid, hir_eq, hic] at hcard
            change 0 < (μ.rowLen r.1 : ℤ) + ((termRow g : ℤ) - (termCol g : ℤ)) - (r.1 : ℤ); omega
          have hU_step : Uset (k + 1) = Uset k ∪ g := by rw [hsplit, hS_g]; simp
          refine ⟨fun i hi c ↦ ?_, fun i hi ↦ ?_, fun s hs ↦ ?_⟩
          · rw [hU_step, mem_union]; rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
            · change (r.1, c) ∈ Uset i ∨ (r.1, c) ∈ g ↔ c < μ.rowLen r.1
              rw [hr_cov.2 c, hm_g r.1 c, hLr, hUr]; omega
            · rw [hcov_lt i hlt c, hm_g i c]
              have : ¬ (L i ≤ c ∧ c < U i) := fun ⟨h1, h2⟩ ↦ by
                have := ((hb_g i).mp (h1.trans_lt h2)).1; rw [hir_eq] at this
                dsimp [r] at this; omega
              simp [this]
          · have hgt : r < i := Fin.mk_lt_mk.mpr hi; rw [hU_step, nu_step_gt T₀ r i hgt]
            by_cases hip : i.1 ≤ T₀.termRow r
            · simp only [hip, ↓reduceIte]
              have hLi := hrow_L i hgt.le (htr_r ▸ hip)
              have hUi_eq := hrow_U_step i.1 hgt hip i.2
              have hlu_i := (hb_g i.1).mpr ⟨hir_eq ▸ hgt.le, htr_r ▸ hip⟩
              have hu_le := mem_iff_lt_rowLen.mp ((mem_cells _).mp (hsub_μ hgB
                ((hm_g i.1 (U i.1 - 1)).mpr ⟨by omega, by omega⟩)))
              dsimp only [r]; refine ⟨by omega, fun c ↦ ?_⟩
              rw [mem_union, (hcov_ge i hgt.le).2 c, hm_g i.1 c, hLi, hUi_eq]; omega
            · simp only [hip, ↓reduceIte]
              have hno : ∀ c, ¬ (L i.1 ≤ c ∧ c < U i.1) := fun c ⟨h1, h2⟩ ↦ by
                have := ((hb_g i.1).mp (h1.trans_lt h2)).2; rw [← htr_r] at this; omega
              have hnu_i : T₀.nu (k + 1) i = T₀.nu k i := by
                change T₀.nu (r.1 + 1) i = T₀.nu r.1 i
                rw [nu_step_gt T₀ r i hgt]; simp [show ¬ i.1 ≤ T₀.termRow r by omega]
              dsimp only [r]; refine ⟨(hcov_ge i hgt.le).1, fun c ↦ ?_⟩
              rw [mem_union, (hcov_ge i hgt.le).2 c, hm_g i.1 c]; simp [hno c]
          · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hs) with heq | hlt
            · obtain rfl : s = r := Fin.ext heq; exact ⟨hd_pos.le, Or.inl ⟨hd_pos, hg_eq_hc ▸ hS_g⟩⟩
            · exact hprev s hlt
    obtain ⟨_, _, hall⟩ := hmain ℓ le_rfl
    refine ⟨⟨T₀, (mem_thcNonneg_iff lam T₀).mpr fun r ↦ (hall r r.2).1⟩, RimHookTableau.ext ?_⟩
    rw [thcToRimHookTableau_blocks]; ext b; simp only [mem_image, mem_filter, mem_univ, true_and]
    refine ⟨fun ⟨r, hd, hb_eq⟩ ↦ ?_, fun hb ↦ ?_⟩
    · rcases (hall r r.2).2 with ⟨_, hSr⟩ | ⟨hd0, _⟩
      exacts [hb_eq ▸ (mem_filter.mp (hSr ▸ mem_singleton_self _)).1, by omega]
    · let r : Fin ℓ := ⟨initRow b, (initRow_le_fst
        (termCell_mem (R.isRimHook b hb))).trans_lt (htr_lt hb)⟩
      have hbS : b ∈ S r := mem_filter.mpr ⟨hb, rfl⟩
      rcases (hall r r.2).2 with ⟨hd, hSr⟩ | ⟨_, hSr⟩
      exacts [by rw [hSr, mem_singleton] at hbS; exact ⟨r, hd, hbS.symm⟩,
        by rw [hSr] at hbS; exact absurd hbS (notMem_empty _)]

/-- **`lem: intersection-of-srt-and-thc`**: a rim hook tableau of `λ` lies in
`SRT_λ ∩ THC_λ^{≥ 0}` iff every rim hook has initial cell at the end of its row and terminal cell
in the first column. -/
theorem mem_srt_inter_thcNonneg_iff {n : ℕ} (lam : n.Partition)
    (R : RimHookTableau (ofPartition lam)) :
    R ∈ Set.range SpecialRimHookTableau.toRimHookTableau ∩
      Set.range (thcToRimHookTableau lam) ↔
      ∀ g ∈ R.blocks,
        initCol g + 1 = (ofPartition lam).rowLen (initRow g) ∧ termCol g = 0 := by
  rw [Set.mem_inter_iff, mem_range_srtToRimHookTableau_iff, mem_range_thcToRimHookTableau_iff]
  exact ⟨fun ⟨h1, h2⟩ g hg ↦ ⟨h2 g hg, h1 g hg⟩,
    fun h ↦ ⟨fun g hg ↦ (h g hg).2, fun g hg ↦ (h g hg).1⟩⟩

/-- **Proposition (`sec:connections`, line 3118)**: if `R` and `T` define the same rim hook tableau
in $\mathrm{SRT}_\lambda \cap \mathrm{THC}_\lambda^{\ge 0}$, then $\mathrm{perm}(T) =
\mathrm{perm}^{\mathrm{SRT}}(R)$. -/
theorem perm_eq_permSRT_of_inter {n : ℕ} {lam : n.Partition}
    (R : SpecialRimHookTableau (ofPartition lam)) (T : ↥(thcNonneg lam))
    (h : R.toRimHookTableau = thcToRimHookTableau lam T) :
    (finCongr (length_partitionToComp lam)).permCongr T.1.perm = permSRT R := by
  have hblk : R.blocks =
      (Finset.univ.filter fun r : Fin (partitionToComp lam).length ↦ 0 < T.1.delta r).image
        T.1.hookCells := by
    simpa only [SpecialRimHookTableau.toRimHookTableau_blocks, thcToRimHookTableau_blocks] using
      congrArg RimHookTableau.blocks h
  let μ := ofPartition lam; ext i'
  let i : Fin (partitionToComp lam).length := finCongr (length_partitionToComp lam).symm i'
  rw [show ((finCongr (length_partitionToComp lam)).permCongr T.1.perm i' : ℕ) =
      (T.1.perm i : ℕ) from congrArg (fun x ↦ (T.1.perm x : ℕ)) (Fin.ext rfl)]
  apply Int.ofNat.inj; have hp_srt := permSRT_apply R i'; have hi_val : i'.1 = i.1 := rfl
  rcases eq_or_lt_of_le ((mem_thcNonneg_iff lam T.1).mp T.2 i) with hd0 | hd_pos
  · have hnone : ∀ g ∈ R.blocks, initDiag g ≠ (i'.1 : ℤ) - (μ.rowLen i'.1 : ℤ) + 1 :=
      fun g hg heq ↦ by
      obtain ⟨r, hr, rfl⟩ := mem_image.mp (hblk ▸ hg)
      have hs := thcHook_spec T (mem_filter.mp hr).2
      have hlt_r := rowLen_pos_of_lt_parts lam r.2
      have hid : initDiag (T.1.hookCells r) =
          (initRow (T.1.hookCells r) : ℤ) - (initCol (T.1.hookCells r) : ℤ) := rfl
      rw [hid, hs.2.1, hs.2.2.2.1, hi_val] at heq; dsimp [μ] at *
      rcases lt_trichotomy r i with hlt | rfl | hgt
      · have := (ofPartition lam).rowLen_anti r.1 i.1 hlt.le; have : r.1 < i.1 := hlt; omega
      · exact absurd (mem_filter.mp hr).2 (by omega)
      · have := (ofPartition lam).rowLen_anti i.1 r.1 hgt.le; have : i.1 < r.1 := hgt; omega
    have hpf : permSRTFun R i' = permSRTDiagFun (ofPartition lam) R i'.1 := rfl
    rw [hpf, permSRTDiagFun_of_notMem R hnone, hi_val] at hp_srt
    have hd_eq := T.1.delta_eq i; rw [hd0.symm, ptc_val_eq] at hd_eq
    change ((T.1.perm i : ℕ) : ℤ) = ((permSRT R i' : ℕ) : ℤ); omega
  · let g := T.1.hookCells i
    have hgR : g ∈ R.blocks := hblk ▸ mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hd_pos⟩)
    have hs := thcHook_spec T hd_pos
    have hlt_i := rowLen_pos_of_lt_parts lam i.2
    have hd_g : initDiag g = (i'.1 : ℤ) - (μ.rowLen i'.1 : ℤ) + 1 := by
      have hid : initDiag g = (initRow g : ℤ) - (initCol g : ℤ) := rfl
      rw [hid, hs.2.1, hs.2.2.2.1, hi_val]; dsimp [μ] at *; omega
    have hpf : permSRTFun R i' = permSRTDiagFun (ofPartition lam) R i'.1 := rfl
    rw [hpf, permSRTDiagFun_of_mem R hgR hd_g, hs.2.2.1] at hp_srt
    have htc_eq : T.1.termCol i = 0 := by
      rw [TunnelHookCovering.termCol_def, ← TunnelHookCovering.nu_def]
      have hrow_p : (ydAt T i.2.le).rowLen (T.1.termRow i) =
          T.1.nu i.1 ⟨T.1.termRow i, T.1.termRow_lt i⟩ := by
        rw [rowLen_ydAt]; simp only [T.1.termRow_lt i, ↓reduceDIte,
          show ¬ T.1.termRow i < i.1 from not_lt.mpr (T.1.row_le_termRow i), ↓reduceIte]
      rw [← hrow_p, ← hs.2.2.2.2, termCol_eq_zero_of_isSpecial (R.isSpecial g hgR)]
    have hp_thc := T.1.perm_apply i; rw [diag0_def, htc_eq] at hp_thc
    change ((T.1.perm i : ℕ) : ℤ) = ((permSRT R i' : ℕ) : ℤ); omega

/-- **Proposition (`sec:connections`, line 3118)**: if `R` and `T` define the same rim hook tableau
in $\mathrm{SRT}_\lambda \cap \mathrm{THC}_\lambda^{\ge 0}$, then $\xi_\lambda(R) = T$. -/
theorem xi_eq_self_of_inter {n : ℕ} {lam : n.Partition}
    (R : SpecialRimHookTableau (ofPartition lam)) (T : ↥(thcNonneg lam))
    (h : R.toRimHookTableau = thcToRimHookTableau lam T) :
    xi lam R = T :=
  Subtype.ext ((thcEquivPerm _).injective
    ((finCongr (length_partitionToComp lam)).permCongr.injective
      ((perm_xi lam R).trans (perm_eq_permSRT_of_inter R T h).symm)))

end SRTTHCBijection

/-! ### Concrete SRT Witnesses -/

section SRTWitnesses

private lemma isSpecial_of_removeRimHook_iff {α : YoungDiagram} {r₀ : ℕ} (hr₀ : (r₀, 0) ∈ α)
    (b : Finset (ℕ × ℕ))
    (hb : ∀ i j, (i, j) ∈ b ↔ (α.removeRimHook (r₀, 0)).rowLen i ≤ j ∧ j < α.rowLen i) :
    IsSpecialRimHookCells b := (show b = α.rimHookCells (r₀, 0) from by
  rw [α.rimHookCells_def, ite_eq_left hr₀]; ext ⟨i, j⟩
  simp only [hb, mem_sdiff, mem_cells, mem_iff_lt_rowLen]; omega) ▸
  isSpecialRimHookCells_rimHookCells hr₀

/-- Concrete partition `λ = (4, 3, 3, 3)` of `13` (paper lines 2753–2793). -/
def lam4333 : Nat.Partition 13 := Nat.Partition.ofSums 13 [4, 3, 3, 3] (by decide)

private lemma l4333_parts : lam4333.parts = ↑[4, 3, 3, 3] := by
  rw [lam4333, Nat.Partition.ofSums_parts]; simp
private lemma l4333_row (r : ℕ) : (ofPartition lam4333).rowLen r =
    if r = 0 then 4 else if r ≤ 3 then 3 else 0 := by
  rw [rowLen_ofPartition, l4333_parts,
    show (↑[4, 3, 3, 3] : Multiset ℕ) = 4 ::ₘ 3 ::ₘ 3 ::ₘ {3} from rfl,
    Multiset.sort_cons _ _ _ (by simp), Multiset.sort_cons _ _ _ (by simp),
    Multiset.sort_cons _ _ _ (by simp), Multiset.sort_singleton]
  rcases r with _ | _ | _ | _ | r <;> rfl

/-- Concrete witness SRT on `λ = (4, 3, 3, 3)` (paper lines 2753–2793). -/
noncomputable def srtWitness4333 : SpecialRimHookTableau (ofPartition lam4333) where
  blocks := { {(0, 0)}, {(0, 1), (0, 2), (0, 3), (1, 0), (1, 1)}, {(2, 0), (2, 1)},
    {(1, 2), (2, 2), (3, 0), (3, 1), (3, 2)} }
  isSpecial g hg := by
    let μ := ofPartition lam4333
    have hμc : μ.colLen 0 = 4 := (colLen_zero_ofPartition lam4333).trans (by rw [l4333_parts]; simp)
    have h10 : (1, 0) ∈ μ := mem_iff_lt_rowLen.mpr (by rw [l4333_row]; decide)
    let ν₁ := μ.removeRimHook (1, 0)
    have hν₁r r : ν₁.rowLen r = if r = 0 then 4 else if r ≤ 2 then 2 else 0 := by
      rw [YoungDiagram.rowLen_removeRimHook h10, YoungDiagram.removeRimHookRowLen_def, hμc]
      dsimp [μ]; rw [l4333_row, l4333_row]
      rcases r with _ | _ | _ | _ | r <;> simp; split_ifs <;> omega
    have h20 : (2, 0) ∈ ν₁ := mem_iff_lt_rowLen.mpr (by rw [hν₁r]; decide)
    have hν₁c : ν₁.colLen 0 = 3 := le_antisymm (not_lt.mp fun h ↦ by
      have := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr h); rw [hν₁r] at this
      split_ifs at this <;> omega) (mem_iff_lt_colLen.mp h20)
    let ν₂ := ν₁.removeRimHook (2, 0)
    have hν₂r r : ν₂.rowLen r = if r = 0 then 4 else if r = 1 then 2 else 0 := by
      rw [YoungDiagram.rowLen_removeRimHook h20, YoungDiagram.removeRimHookRowLen_def, hν₁c]
      dsimp [ν₁]; rw [hν₁r, hν₁r]; rcases r with _ | _ | _ | _ | r <;> simp
    have h00_2 : (0, 0) ∈ ν₂ := mem_iff_lt_rowLen.mpr (by rw [hν₂r]; decide)
    have hν₂c : ν₂.colLen 0 = 2 := le_antisymm (not_lt.mp fun h ↦ by
      have := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr h); rw [hν₂r] at this
      split_ifs at this <;> omega)
      (mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by rw [hν₂r]; decide) : (1, 0) ∈ ν₂))
    let ν₃ := ν₂.removeRimHook (0, 0)
    have hν₃r r : ν₃.rowLen r = if r = 0 then 1 else 0 := by
      rw [YoungDiagram.rowLen_removeRimHook h00_2, YoungDiagram.removeRimHookRowLen_def, hν₂c]
      dsimp [ν₂]; rw [hν₂r, hν₂r]; rcases r with _ | _ | _ | _ | r <;> simp
    have h00_3 : (0, 0) ∈ ν₃ := mem_iff_lt_rowLen.mpr (by rw [hν₃r]; decide)
    have hν₃c : ν₃.colLen 0 = 1 := le_antisymm (not_lt.mp fun h ↦ by
      have := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr h); rw [hν₃r] at this
      split_ifs at this <;> omega) (mem_iff_lt_colLen.mp h00_3)
    rcases mem_insert.mp hg with rfl | hg'
    · exact isSpecial_of_removeRimHook_iff h00_3 _ fun i j ↦ by
        rw [YoungDiagram.rowLen_removeRimHook h00_3, YoungDiagram.removeRimHookRowLen_def,
          hν₃c, hν₃r]
        rcases i with _ | i <;> simp
    · rcases mem_insert.mp hg' with rfl | hg''
      · exact isSpecial_of_removeRimHook_iff h00_2 _ fun i j ↦ by
          rw [hν₃r, hν₂r]; rcases i with _ | _ | i <;> simp <;> omega
      · rcases mem_insert.mp hg'' with rfl | hg'''
        · exact isSpecial_of_removeRimHook_iff h20 _ fun i j ↦ by
            rw [hν₂r, hν₁r]; rcases i with _ | _ | _ | i <;> simp <;> omega
        · rw [mem_singleton.mp hg''']; exact isSpecial_of_removeRimHook_iff h10 _ fun i j ↦ by
            have hb₄ : (i, j) ∈ ({(1, 2), (2, 2), (3, 0), (3, 1), (3, 2)} : Finset (ℕ × ℕ)) ↔
                (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j ≤ 2) := by
              simp only [mem_insert, mem_singleton, Prod.mk.injEq]; omega
            rw [hb₄]; dsimp [μ]; rw [hν₁r, l4333_row]; split_ifs <;> omega
  disjoint := by
    rw [coe_insert, coe_insert, coe_insert, coe_singleton, Set.pairwiseDisjoint_insert]
    refine ⟨?_, fun _ hx _ ↦ by rcases hx with rfl | rfl | rfl <;> decide⟩
    rw [Set.pairwiseDisjoint_insert]
    refine ⟨?_, fun _ hx _ ↦ by rcases hx with rfl | rfl <;> decide⟩
    rw [Set.pairwiseDisjoint_insert]
    exact ⟨Set.pairwiseDisjoint_singleton _ _,
      fun _ hx _ ↦ by rw [Set.mem_singleton_iff.mp hx]; decide⟩
  cover := by
    rw [show (ofPartition lam4333).cells = {(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2),
        (2, 0), (2, 1), (2, 2), (3, 0), (3, 1), (3, 2)} from by
      ext ⟨i, j⟩; simp only [mem_cells, mem_iff_lt_rowLen, mem_insert, mem_singleton, Prod.mk.injEq]
      rw [l4333_row]; split_ifs <;> omega]; decide

/-- Verification of `srtWitness4333`: `permSRT = ![1, 3, 0, 2]` and
`srtWitness4333 ∉ Set.range (thcToRimHookTableau lam4333)` since `(0, 0)` is not at the end of
row `0`. -/
theorem srtWitness4333_spec :
    lam4333.parts.card = 4 ∧
    (∀ i : Fin lam4333.parts.card, (permSRT srtWitness4333 i : ℕ) = [1, 3, 0, 2].getD i.1 0) ∧
    srtWitness4333.toRimHookTableau ∉ Set.range (thcToRimHookTableau lam4333) := by
  let b₀ : Finset (ℕ × ℕ) := {(0, 0)}
  let b₁ : Finset (ℕ × ℕ) := {(0, 1), (0, 2), (0, 3), (1, 0), (1, 1)}
  let b₂ : Finset (ℕ × ℕ) := {(2, 0), (2, 1)}
  let b₃ : Finset (ℕ × ℕ) := {(1, 2), (2, 2), (3, 0), (3, 1), (3, 2)}
  have hb : srtWitness4333.blocks = {b₀, b₁, b₂, b₃} := rfl
  have hpf (i) :
      permSRTFun srtWitness4333 i = permSRTDiagFun (ofPartition lam4333) srtWitness4333 i.1 := rfl
  have hr : (ofPartition lam4333).rowLen 0 = 4 ∧ (ofPartition lam4333).rowLen 1 = 3 ∧
      (ofPartition lam4333).rowLen 2 = 3 ∧ (ofPartition lam4333).rowLen 3 = 3 := by
    simp only [l4333_row]; decide
  have h1 : initDiag b₁ = (0 : ℤ) - (ofPartition lam4333).rowLen 0 + 1 ∧ termRow b₁ = 1 := by
    rw [hr.1]; decide
  have h2 : initDiag b₃ = (1 : ℤ) - (ofPartition lam4333).rowLen 1 + 1 ∧ termRow b₃ = 3 := by
    rw [hr.2.1]; decide
  have h0 : initDiag b₀ = (2 : ℤ) - (ofPartition lam4333).rowLen 2 + 1 ∧ termRow b₀ = 0 := by
    rw [hr.2.2.1]; decide
  have h3 : initDiag b₂ = (3 : ℤ) - (ofPartition lam4333).rowLen 3 + 1 ∧ termRow b₂ = 2 := by
    rw [hr.2.2.2]; decide
  refine ⟨by rw [l4333_parts]; simp, fun i ↦ ?_, fun hmem ↦ ?_⟩
  · have hm := permSRT_apply srtWitness4333 i; rcases i with ⟨_ | _ | _ | _ | k, hk⟩
    · rw [hpf, permSRTDiagFun_of_mem _ (hb ▸ mem_insert_of_mem (mem_insert_self _ _)) h1.1,
        h1.2] at hm
      change _ = (1 : ℕ); omega
    · rw [hpf, permSRTDiagFun_of_mem _ (hb ▸ mem_insert_of_mem (mem_insert_of_mem
        (mem_insert_of_mem (mem_singleton_self _)))) h2.1, h2.2] at hm; change _ = (3 : ℕ); omega
    · rw [hpf, permSRTDiagFun_of_mem _ (hb ▸ mem_insert_self _ _) h0.1, h0.2] at hm
      change _ = (0 : ℕ); omega
    · rw [hpf, permSRTDiagFun_of_mem _ (hb ▸ mem_insert_of_mem (mem_insert_of_mem
        (mem_insert_self _ _))) h3.1, h3.2] at hm; change _ = (2 : ℕ); omega
    · exfalso; have : lam4333.parts.card = 4 := by rw [l4333_parts]; simp
      omega
  · have hb₀_mem : b₀ ∈ srtWitness4333.toRimHookTableau.blocks := by
      rw [SpecialRimHookTableau.toRimHookTableau_blocks, hb]; exact mem_insert_self _ _
    have hc := (mem_range_thcToRimHookTableau_iff lam4333 _).mp hmem b₀ hb₀_mem
    have hic : initCol b₀ = 0 ∧ initRow b₀ = 0 := by decide
    rw [hic.1, hic.2, hr.1] at hc; omega

/-- Concrete partition `λ = (2, 1)` of `3` witnessing `SRT_λ ∩ THC_λ^{≥ 0}`. -/
def lam21 : Nat.Partition 3 := Nat.Partition.ofSums 3 [2, 1] (by decide)
private lemma l21_parts : lam21.parts = ↑[2, 1] := by
  rw [lam21, Nat.Partition.ofSums_parts]; simp
private lemma l21_row (r : ℕ) : (ofPartition lam21).rowLen r =
    if r = 0 then 2 else if r = 1 then 1 else 0 := by
  rw [rowLen_ofPartition, l21_parts, show (↑[2, 1] : Multiset ℕ) = 2 ::ₘ {1} from rfl,
    Multiset.sort_cons _ _ _ (by simp), Multiset.sort_singleton]
  rcases r with _ | _ | r <;> rfl

/-- Witness in `SRT_{(2,1)} ∩ THC_{(2,1)}^{≥ 0}` with blocks `{(0,0),(0,1)}` and `{(1,0)}`. -/
noncomputable def srtWitness21 : SpecialRimHookTableau (ofPartition lam21) where
  blocks := { {(0, 0), (0, 1)}, {(1, 0)} }
  isSpecial g hg := by
    let μ := ofPartition lam21; let ν := μ.removeRimHook (1, 0)
    have hμc : μ.colLen 0 = 2 := (colLen_zero_ofPartition lam21).trans (by rw [l21_parts]; simp)
    have h10 : (1, 0) ∈ μ := mem_iff_lt_rowLen.mpr (by rw [l21_row]; decide)
    have hνr r : ν.rowLen r = if r = 0 then 2 else 0 := by
      rw [YoungDiagram.rowLen_removeRimHook h10, YoungDiagram.removeRimHookRowLen_def, hμc]
      dsimp [μ]; rw [l21_row, l21_row]; rcases r with _ | _ | r <;> simp
    have h00 : (0, 0) ∈ ν := mem_iff_lt_rowLen.mpr (by rw [hνr]; decide)
    have hνc : ν.colLen 0 = 1 := le_antisymm (not_lt.mp fun h ↦ by
      have := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr h); rw [hνr] at this
      split_ifs at this <;> omega) (mem_iff_lt_colLen.mp h00)
    rcases mem_insert.mp hg with rfl | hg'
    · exact isSpecial_of_removeRimHook_iff h00 _ fun i j ↦ by
        rw [YoungDiagram.rowLen_removeRimHook h00, YoungDiagram.removeRimHookRowLen_def, hνc, hνr]
        rcases i with _ | i <;> simp; omega
    · rw [mem_singleton.mp hg']; exact isSpecial_of_removeRimHook_iff h10 _ fun i j ↦ by
        dsimp [μ]; rw [hνr, l21_row]; rcases i with _ | _ | i <;> simp; omega
  disjoint := by
    rw [coe_insert, coe_singleton, Set.pairwiseDisjoint_insert]
    exact ⟨Set.pairwiseDisjoint_singleton _ _,
      fun _ hx _ ↦ by rw [Set.mem_singleton_iff.mp hx]; decide⟩
  cover := by
    rw [show (ofPartition lam21).cells = {(0, 0), (0, 1), (1, 0)} from by
      ext ⟨i, j⟩; simp only [mem_cells, mem_iff_lt_rowLen, mem_insert, mem_singleton, Prod.mk.injEq]
      rw [l21_row]; split_ifs <;> omega]; decide

/-- Non-vacuity check for `mem_srt_inter_thcNonneg_iff`, `perm_eq_permSRT_of_inter`, and
`xi_eq_self_of_inter`. -/
theorem srtWitness21_inter_spec :
    srtWitness21.toRimHookTableau ∈ Set.range SpecialRimHookTableau.toRimHookTableau ∩
      Set.range (thcToRimHookTableau lam21) ∧
    (finCongr (length_partitionToComp lam21)).permCongr (xi lam21 srtWitness21).1.perm =
      permSRT srtWitness21 := by
  refine ⟨(mem_srt_inter_thcNonneg_iff lam21 _).mpr fun g hg ↦ ?_, perm_xi lam21 srtWitness21⟩
  rcases mem_insert.mp hg with rfl | hg'
  · rw [show initCol {(0, 0), (0, 1)} = 1 by decide, show initRow {(0, 0), (0, 1)} = 0 by decide,
      l21_row]; exact ⟨rfl, by decide⟩
  · rw [mem_singleton.mp hg', show initCol {(1, 0)} = 0 by decide,
      show initRow {(1, 0)} = 1 by decide, l21_row]; exact ⟨rfl, by decide⟩


end SRTWitnesses

end Papers.arxiv_2511_18156
