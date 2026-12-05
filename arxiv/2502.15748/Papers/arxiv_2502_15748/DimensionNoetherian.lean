module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Ameri, Behnam Afshar, "Zariski
   topology of (Krasner) hyperrings", arXiv:2502.15748 (v1), https://arxiv.org/abs/2502.15748.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15748.ZariskiTopology
public import Mathlib.Topology.NoetherianSpace

/-!
# Section 3 (Part 2a): Krull Dimension, Compactness, Noetherian/Artinian Spectra, and Components

This module formalizes Definition `\ref{iii-21}` through Theorem `\ref{iii-30}` of Reza Ameri
and Behnam Afshar, *Zariski topology of (Krasner) hyperrings* (`arXiv:2502.15748v1`), covering:
- Height `h(P)` and Krull dimension `dim(R)` (Definition `\ref{iii-21}`),
- Equivalence `Spec(R) is T₁ ↔ dim(R) ≤ 0 ↔ Spec(R) is T₂ ↔ mSpec(R) = Spec(R)`
  (Theorem `\ref{iii-22}`, Corollary `\ref{iii-23}`),
- Quasi-compactness of `Spec(R)` and basic open sets `W(x)` (Propositions `\ref{iii-24}` and
  `\ref{iii-25}`),
- Artinian and Noetherian commutative Krasner hyperrings, Hopkins–Levitzki equivalence,
  irreducible components `V(P)` of minimal primes, and connectedness of local hyperrings
  (Remark `\ref{iii-26}` through Theorem `\ref{iii-30}`).
-/

@[expose] public section

namespace Papers.arxiv_2502_15748

open Topology

universe u

section DimensionAndSeparation
variable {R : Type u} [CommKrasnerHyperring R]

/-- Definition `\ref{iii-21}`: Height `h(P)` of a prime hyperideal `P ∈ Spec(R)` and Krull
dimension `dim(R) = sup {h(P) | P ∈ Spec(R)}`. Every Krasner hyperfield has `dim(K) = 0`. -/
theorem def3_21_height_and_dim (P : Spec R) (K : Type u) [KrasnerHyperfield K] :
    KrasnerSpectrum.height P = Order.height P ∧
      KrasnerSpectrum.krullDim R = Order.krullDim (Spec R) ∧
      KrasnerSpectrum.krullDim K = 0 :=
  ⟨rfl, rfl, KrasnerSpectrum.krullDim_eq_zero_of_krasnerHyperfield K⟩

/-- Theorem `\ref{iii-22}`: `Spec(R)` is a `T₁`-space if and only if `dim(R) ≤ 0` if and only if
`Spec(R)` is a Hausdorff (`T₂`) space. -/
theorem thm3_22_t1_iff_dim_zero_iff_t2 :
    (T1Space (Spec R) ↔ KrasnerSpectrum.krullDim R ≤ 0) ∧
      (KrasnerSpectrum.krullDim R ≤ 0 ↔ T2Space (Spec R)) ∧
      (T1Space (Spec R) ↔ T2Space (Spec R)) :=
  ⟨KrasnerSpectrum.t1Space_iff_krullDim_le_zero,
   KrasnerSpectrum.t2Space_iff_krullDim_le_zero.symm,
   KrasnerSpectrum.t1Space_iff_krullDim_le_zero.trans
     KrasnerSpectrum.t2Space_iff_krullDim_le_zero.symm⟩

/-- Corollary `\ref{iii-23}`: `Spec(R)` is a `T₁`-space if and only if every prime hyperideal of
`R` is maximal (`mSpec(R) = Spec(R)`). -/
theorem cor3_23_t1_iff_mSpec_eq_Spec :
    T1Space (Spec R) ↔ Set.range (KrasnerMaxSpectrum.toKrasnerSpectrum (R := R)) = Set.univ :=
  KrasnerSpectrum.t1Space_iff_range_toKrasnerSpectrum_eq_univ

end DimensionAndSeparation

section Compactness
variable {R : Type u} [CommKrasnerHyperring R]

/-- Proposition `\ref{iii-24}`: For every commutative Krasner hyperring `R`, `Spec(R)` is a
quasi-compact space under the Zariski topology. -/
theorem prop3_24_spec_compact : CompactSpace (Spec R) :=
  KrasnerSpectrum.instCompactSpace

/-- Proposition `\ref{iii-25}`: For every `x ∈ R`, `W(x)` is a quasi-compact open subset of
`Spec(R)`, and an open subset `U ⊆ Spec(R)` is quasi-compact if and only if `U` is a finite union
of basic open subsets `W(xᵢ)`. -/
theorem prop3_25_basicOpen_compact (x : R) (U : Set (Spec R)) (hU : IsOpen U) :
    IsCompact (def3_17_W x) ∧
      (IsCompact U ↔ ∃ s : Finset R, U = ⋃ a ∈ s, def3_17_W a) := by
  refine ⟨KrasnerSpectrum.isCompact_basicOpen x, ⟨fun hcomp ↦ ?_, ?_⟩⟩
  · obtain ⟨I, f, hU_eq, hf⟩ :=
      KrasnerSpectrum.isTopologicalBasis_basicOpen.open_eq_iUnion hU
    choose g hg using fun i ↦ hf i
    have hU_eq' : U = ⋃ i : I, KrasnerSpectrum.basicOpen (g i) := by
      rw [hU_eq]
      exact Set.iUnion_congr fun i ↦ (hg i).symm
    rw [hU_eq'] at hcomp
    obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover (fun i ↦ KrasnerSpectrum.basicOpen (g i))
      (fun i ↦ KrasnerSpectrum.isOpen_basicOpen (g i)) Set.Subset.rfl
    classical
    refine ⟨t.image g, le_antisymm ?_ ?_⟩
    · intro z hz
      rw [hU_eq'] at hz
      rcases Set.mem_iUnion₂.mp (ht hz) with ⟨i, hit, hzi⟩
      exact Set.mem_iUnion₂.mpr ⟨g i, Finset.mem_image_of_mem g hit, hzi⟩
    · intro z hz
      rcases Set.mem_iUnion₂.mp hz with ⟨a, ha, hza⟩
      rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
      rw [hU_eq']
      exact Set.mem_iUnion.mpr ⟨i, hza⟩
  · rintro ⟨s, rfl⟩
    exact s.isCompact_biUnion fun a _ ↦ KrasnerSpectrum.isCompact_basicOpen a

end Compactness

section ArtinianNoetherianAndComponents
variable {R : Type u} [CommKrasnerHyperring R]

private lemma exists_eq_succ_of_wellFoundedLT {α : Type*} [PartialOrder α] (hwf : WellFoundedLT α)
    (f : ℕ → α) (hf : ∀ n, f (n + 1) ≤ f n) : ∃ n : ℕ, f (n + 1) = f n := by
  by_contra! hne
  have hlt : ∀ n : ℕ, f (n + 1) < f n := fun n ↦ lt_of_le_of_ne (hf n) (hne n)
  have hacc := hwf.apply (f 0)
  generalize hx : f 0 = x at hacc
  have hstep : ∀ (x : α), Acc (· < ·) x → ∀ n : ℕ, f n = x → False := by
    intro y hy
    induction hy with
    | intro y _ ih =>
      intro n hfn
      subst hfn
      exact ih (f (n + 1)) (hlt n) (n + 1) rfl
  exact hstep x hacc 0 hx

private lemma exists_eq_succ_of_wellFoundedGT {α : Type*} [PartialOrder α] (hwf : WellFoundedGT α)
    (f : ℕ → α) (hf : ∀ n, f n ≤ f (n + 1)) : ∃ n : ℕ, f n = f (n + 1) := by
  by_contra! hne
  have hlt : ∀ n : ℕ, f n < f (n + 1) := fun n ↦ lt_of_le_of_ne (hf n) (hne n)
  have hacc := hwf.apply (f 0)
  generalize hx : f 0 = x at hacc
  have hstep : ∀ (x : α), Acc (· > ·) x → ∀ n : ℕ, f n = x → False := by
    intro y hy
    induction hy with
    | intro y _ ih =>
      intro n hfn
      subst hfn
      exact ih (f (n + 1)) (hlt n) (n + 1) rfl
  exact hstep x hacc 0 hx

lemma isMaximal_of_isArtinian_isPrime (hArt : Hyperideal.IsArtinian R)
    {P : Hyperideal R} (hP : P.IsPrime) : P.IsMaximal := by
  refine ⟨hP.1, fun M hPM ↦ ?_⟩
  obtain ⟨x, hxM, hxP⟩ := IsConcreteLE.exists_of_lt hPM
  have hpow_not_P : ∀ k : ℕ, x ^ k ∉ P := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero]
      exact fun h1 ↦ hP.1 (Hyperideal.eq_top_iff_one_mem.mpr h1)
    | succ d ih =>
      rw [pow_succ]
      intro hmul
      exact ((Hyperideal.isPrime_iff_mem_mul.mp hP).2 _ _ hmul).elim ih hxP
  let f : ℕ → Hyperideal R := fun n ↦ Hyperideal.span ({x ^ n} : Set R)
  have hf : ∀ n : ℕ, f (n + 1) ≤ f n := by
    intro n z hz
    obtain ⟨r, rfl⟩ := Hyperideal.mem_span_singleton.mp hz
    rw [Hyperideal.mem_span_singleton]
    exact ⟨r * x, by rw [pow_succ]; ac_rfl⟩
  obtain ⟨n, hn⟩ := exists_eq_succ_of_wellFoundedLT hArt f hf
  have hmem_n : x ^ n ∈ Hyperideal.span ({x ^ (n + 1)} : Set R) := by
    change x ^ n ∈ f (n + 1)
    rw [hn]
    exact Hyperideal.subset_span (Set.mem_singleton _)
  obtain ⟨r, hr⟩ := Hyperideal.mem_span_singleton.mp hmem_n
  have h0_mem : (0 : R) ∈ (x ^ n * ·) '' HyperAdd.hadd 1 (-(r * x)) := by
    rw [NonUnitalKrasnerHyperring.mul_hadd, mul_one, mul_neg,
      show x ^ n * (r * x) = r * x ^ (n + 1) by rw [pow_succ]; ac_rfl, hr]
    exact Polygroup.zero_mem_hadd_neg (x ^ n)
  rcases h0_mem with ⟨u, hu1, hxu0⟩
  dsimp only at hxu0
  have huP : u ∈ P :=
    ((Hyperideal.isPrime_iff_mem_mul.mp hP).2 _ _ (hxu0 ▸ P.zero_mem)).resolve_left (hpow_not_P n)
  have h1_mem : (1 : R) ∈ HyperAdd.hadd u (r * x) := by
    simpa only [neg_neg] using (Polygroup.mem_hadd_rev hu1).1
  exact Hyperideal.eq_top_iff_one_mem.mpr
    (M.hadd_subset (hPM.le huP) (M.mul_left_mem r hxM) h1_mem)

private def idealListProd : List (Hyperideal R) → Hyperideal R
  | [] => ⊤
  | I :: l => I * idealListProd l

lemma exists_finset_mSpec_of_isArtinian (hArt : Hyperideal.IsArtinian R) :
    ∃ s : Finset (mSpec R), ∀ N : mSpec R, N ∈ s := by
  classical
  let S : Set (Hyperideal R) :=
    {I | ∃ s : Finset (mSpec R), I = ⨅ M ∈ s, M.asHyperideal}
  have hSne : S.Nonempty := ⟨⊤, ∅, by simp⟩
  let I₀ : Hyperideal R := WellFounded.min hArt S hSne
  have hI₀_mem : I₀ ∈ S := WellFounded.min_mem hArt S hSne
  rcases hI₀_mem with ⟨s₀, hs₀⟩
  refine ⟨s₀, fun N ↦ ?_⟩
  have hmem_inf : I₀ ⊓ N.asHyperideal ∈ S := by
    refine ⟨insert N s₀, ?_⟩
    rw [hs₀, Finset.iInf_insert, inf_comm]
  have hI₀_le_N : I₀ ≤ N.asHyperideal := by
    have hinf_eq : I₀ ⊓ N.asHyperideal = I₀ := by
      by_contra hne
      exact WellFounded.not_lt_min hArt S hmem_inf (lt_of_le_of_ne inf_le_left hne)
    exact (le_inf_iff.mp hinf_eq.ge).2
  rw [hs₀] at hI₀_le_N
  have hprod_le :
      idealListProd (s₀.toList.map KrasnerMaxSpectrum.asHyperideal) ≤ N.asHyperideal := by
    refine le_trans ?_ hI₀_le_N
    refine le_iInf fun M ↦ le_iInf fun hMs ↦ ?_
    have hmem_list : M ∈ s₀.toList := Finset.mem_toList.mpr hMs
    clear hmem_inf hMs hs₀ I₀ hI₀_le_N
    generalize s₀.toList = l₀ at hmem_list ⊢
    induction l₀ with
    | nil => cases hmem_list
    | cons a l ih =>
      rw [List.map_cons, idealListProd]
      rw [List.mem_cons] at hmem_list
      rcases hmem_list with rfl | hmem_l
      · exact Hyperideal.mul_le_inf.trans inf_le_left
      · exact Hyperideal.mul_le_inf.trans (inf_le_right.trans (ih hmem_l))
  have hex : ∃ M ∈ s₀.toList, M.asHyperideal ≤ N.asHyperideal := by
    clear hmem_inf hI₀_le_N hs₀ I₀
    generalize s₀.toList = l₀ at hprod_le ⊢
    induction l₀ with
    | nil =>
      rw [List.map_nil, idealListProd] at hprod_le
      exact absurd (eq_top_iff.mpr hprod_le) N.isMaximal.1
    | cons a l ih =>
      rw [List.map_cons, idealListProd] at hprod_le
      rcases N.isMaximal.isPrime.2 hprod_le with ha | hl
      · exact ⟨a, List.mem_cons_self, ha⟩
      · obtain ⟨M, hMl, hMN⟩ := ih hl
        exact ⟨M, List.mem_cons_of_mem a hMl, hMN⟩
  rcases hex with ⟨M, hMl, hMN⟩
  have hMeq : M = N :=
    KrasnerMaxSpectrum.ext (le_antisymm hMN (by
      by_contra hnot
      exact N.isMaximal.1 (M.isMaximal.2 _ (lt_of_le_of_ne hMN fun h ↦ hnot (h ▸ le_rfl)))))
  subst hMeq
  exact Finset.mem_toList.mp hMl

lemma finite_mSpec_of_isArtinian (hArt : Hyperideal.IsArtinian R) :
    Finite (mSpec R) := by
  obtain ⟨s₀, hall⟩ := exists_finset_mSpec_of_isArtinian hArt
  exact @Finite.of_fintype (mSpec R) ⟨s₀, hall⟩

private lemma hyperideal_span_union (S T : Set R) :
    Hyperideal.span (S ∪ T) = Hyperideal.span S ⊔ Hyperideal.span T :=
  le_antisymm
    (Hyperideal.span_le.mpr (Set.union_subset
      (fun _ hx ↦ (le_sup_left : Hyperideal.span S ≤ _) (Hyperideal.subset_span hx))
      (fun _ hx ↦ (le_sup_right : Hyperideal.span T ≤ _) (Hyperideal.subset_span hx))))
    (sup_le (Hyperideal.giSpan.gc.monotone_l Set.subset_union_left)
      (Hyperideal.giSpan.gc.monotone_l Set.subset_union_right))

lemma isNoetherian_iff_exists_finset_span :
    Hyperideal.IsNoetherian R ↔
      ∀ I : Hyperideal R, ∃ s : Finset R, Hyperideal.span (s : Set R) = I := by
  classical
  refine ⟨fun hNoeth I ↦ ?_, fun hfg ↦ ?_⟩
  · let S : Set (Hyperideal R) :=
      {J | J ≤ I ∧ ∃ s : Finset R, Hyperideal.span (s : Set R) = J}
    have hSne : S.Nonempty :=
      ⟨⊥, bot_le, ∅, eq_bot_iff.mpr (Hyperideal.span_le.mpr (by simp))⟩
    let J₀ : Hyperideal R := WellFounded.min hNoeth S hSne
    have hJ₀ : J₀ ∈ S := WellFounded.min_mem hNoeth S hSne
    rcases hJ₀ with ⟨hJ₀I, s₀, hs₀⟩
    refine ⟨s₀, hs₀.trans (le_antisymm hJ₀I fun x hxI ↦ ?_)⟩
    by_contra hxJ₀
    have hlt : J₀ < J₀ ⊔ Hyperideal.span ({x} : Set R) :=
      lt_of_le_of_ne le_sup_left fun heq ↦
        hxJ₀ (heq ▸ (le_sup_right : Hyperideal.span ({x} : Set R) ≤ _)
          (Hyperideal.subset_span (Set.mem_singleton x)))
    have hmem' : J₀ ⊔ Hyperideal.span ({x} : Set R) ∈ S := by
      refine ⟨sup_le hJ₀I (Hyperideal.span_le.mpr (Set.singleton_subset_iff.mpr hxI)),
        insert x s₀, ?_⟩
      rw [Finset.coe_insert, Set.insert_eq, hyperideal_span_union, sup_comm, hs₀]
    exact WellFounded.not_lt_min hNoeth S hmem' hlt
  · by_contra hnotNoeth
    let Bad : Set (Hyperideal R) := {I : Hyperideal R | ¬ Acc (· > ·) I}
    have hBad_ne : Bad.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      apply hnotNoeth
      refine WellFounded.intro fun I ↦ ?_
      by_contra hnotAcc
      have hmem : I ∈ Bad := hnotAcc
      rw [hempty] at hmem
      exact hmem
    have hstep : ∀ I ∈ Bad, ∃ J ∈ Bad, I < J := by
      intro I hIBad
      by_contra! hall
      exact hIBad ⟨I, fun J hIJ ↦ by
        by_contra hJBad
        exact hall J hJBad hIJ⟩
    choose next hnextBad hnextLt using hstep
    let seq : ℕ → {I : Hyperideal R // I ∈ Bad} :=
      Nat.rec ⟨hBad_ne.choose, hBad_ne.choose_spec⟩ fun _ ih ↦
        ⟨next ih.1 ih.2, hnextBad ih.1 ih.2⟩
    have hseq_mono : Monotone (fun n ↦ (seq n).1) :=
      monotone_nat_of_le_succ fun n ↦ (hnextLt (seq n).1 (seq n).2).le
    let I : Hyperideal R := ⨆ n : ℕ, (seq n).1
    obtain ⟨s, hs⟩ := hfg I
    have hex_idx : ∀ x ∈ s, ∃ n : ℕ, x ∈ (seq n).1 := by
      intro x hx
      have hxI : x ∈ I := hs ▸ Hyperideal.subset_span hx
      rcases Hyperideal.mem_iSup_iff.mp hxI with ⟨l, hl, hxl⟩
      choose idx hidx using hl
      let m : ℕ := (l.attach.map fun a ↦ idx a.1 a.2).foldr max 0
      refine ⟨m, (seq m).1.haddList_subset (fun y hy ↦ ?_) hxl⟩
      have hle_m : idx y hy ≤ m := by
        have hmem_map : idx y hy ∈ l.attach.map fun a ↦ idx a.1 a.2 :=
          List.mem_map.mpr ⟨⟨y, hy⟩, List.mem_attach l ⟨y, hy⟩, rfl⟩
        clear hidx hxl
        dsimp only [m]
        generalize (l.attach.map fun a ↦ idx a.1 a.2) = ns at hmem_map ⊢
        induction ns with
        | nil => cases hmem_map
        | cons a tl ih =>
          rw [List.mem_cons] at hmem_map
          rcases hmem_map with rfl | htl
          · exact le_max_left _ _
          · exact le_trans (ih htl) (le_max_right _ _)
      exact hseq_mono hle_m (hidx y hy)
    choose idx hidx using hex_idx
    let N : ℕ := s.sup fun x ↦ if hx : x ∈ s then idx x hx else 0
    have hle_N : I ≤ (seq N).1 := by
      rw [← hs]
      refine Hyperideal.span_le.mpr fun x hx ↦ ?_
      have hle_x : idx x hx ≤ N := by
        have h1 : (if hx' : x ∈ s then idx x hx' else 0) ≤ N :=
          Finset.le_sup (f := fun y ↦ if hy : y ∈ s then idx y hy else 0) hx
        by_cases hx' : x ∈ s
        · simpa [hx'] using h1
        · exact absurd hx hx'
      exact hseq_mono hle_x (hidx x hx)
    have hge : (seq (N + 1)).1 ≤ (seq N).1 := le_trans (le_iSup (fun n ↦ (seq n).1) (N + 1)) hle_N
    exact not_lt_of_ge hge (hnextLt (seq N).1 (seq N).2)

lemma hyperideal_sup_inf_eq_of_le {A B C : Hyperideal R} (hAC : A ≤ C) :
    (A ⊔ B) ⊓ C = A ⊔ (B ⊓ C) := by
  refine le_antisymm ?_ (sup_le (le_inf le_sup_left hAC) (inf_le_inf_right C le_sup_right))
  rintro x ⟨hxAB, hxC⟩
  rcases Hyperideal.mem_sup_iff.mp hxAB with ⟨a, haA, b, hbB, hxab⟩
  have hb_mem : b ∈ HyperAdd.hadd (-a) x := (Polygroup.mem_hadd_rev hxab).2
  have hbC : b ∈ C := C.hadd_subset (C.neg_mem (hAC haA)) hxC hb_mem
  exact Hyperideal.mem_sup_iff.mpr ⟨a, haA, b, ⟨hbB, hbC⟩, hxab⟩

lemma wellFoundedLT_Icc_of_split {A B C : Hyperideal R} (hAB : A ≤ B) (hBC : B ≤ C)
    (h1 : WellFoundedLT (Set.Icc A B)) (h2 : WellFoundedLT (Set.Icc B C)) :
    WellFoundedLT (Set.Icc A C) := by
  let φ : Set.Icc A C → Set.Icc A B × Set.Icc B C := fun L ↦
    (⟨L.1 ⊓ B, le_inf L.2.1 hAB, inf_le_right⟩,
     ⟨L.1 ⊔ B, le_sup_right, sup_le L.2.2 hBC⟩)
  exact Subrelation.wf (r := InvImage (· < ·) φ) (fun {L₁ L₂} hlt ↦ by
    have hle1 : L₁.1 ⊓ B ≤ L₂.1 ⊓ B := inf_le_inf_right B hlt.le
    have hle2 : L₁.1 ⊔ B ≤ L₂.1 ⊔ B := sup_le_sup_right (a := L₁.1) (b := L₂.1) hlt.le B
    by_cases heq1 : L₁.1 ⊓ B = L₂.1 ⊓ B
    · refine Prod.lt_iff.mpr (Or.inr ⟨(Subtype.ext heq1).le, lt_of_le_of_ne hle2 fun heq2 ↦
        hlt.ne (Subtype.ext ?_)⟩)
      have heq2' : L₁.1 ⊔ B = L₂.1 ⊔ B := congrArg Subtype.val heq2
      calc
        L₁.1 = L₁.1 ⊔ (L₁.1 ⊓ B) := sup_inf_self.symm
        _ = L₁.1 ⊔ (B ⊓ L₂.1) := by rw [heq1, inf_comm]
        _ = (L₁.1 ⊔ B) ⊓ L₂.1 := (hyperideal_sup_inf_eq_of_le hlt.le).symm
        _ = (L₂.1 ⊔ B) ⊓ L₂.1 := by rw [heq2']
        _ = L₂.1 := inf_of_le_right le_sup_left
    · exact Prod.lt_iff.mpr (Or.inl ⟨lt_of_le_of_ne hle1
        (fun h ↦ heq1 (congrArg Subtype.val h)), hle2⟩))
    (InvImage.wf φ Prod.wellFoundedLT)

lemma wellFoundedGT_Icc_of_split {A B C : Hyperideal R} (hAB : A ≤ B) (hBC : B ≤ C)
    (h1 : WellFoundedGT (Set.Icc A B)) (h2 : WellFoundedGT (Set.Icc B C)) :
    WellFoundedGT (Set.Icc A C) := by
  let φ : (Set.Icc A C)ᵒᵈ → (Set.Icc A B)ᵒᵈ × (Set.Icc B C)ᵒᵈ := fun L ↦
    (OrderDual.toDual (⟨(OrderDual.ofDual L).1 ⊓ B,
      le_inf (OrderDual.ofDual L).2.1 hAB, inf_le_right⟩ : Set.Icc A B),
     OrderDual.toDual (⟨(OrderDual.ofDual L).1 ⊔ B, le_sup_right,
      sup_le (OrderDual.ofDual L).2.2 hBC⟩ : Set.Icc B C))
  exact Subrelation.wf (r := InvImage (· < ·) φ) (fun {L₁ L₂} hlt ↦ by
    have hlt' : (OrderDual.ofDual L₂).1 < (OrderDual.ofDual L₁).1 := hlt
    have hle1 : (OrderDual.ofDual L₂).1 ⊓ B ≤ (OrderDual.ofDual L₁).1 ⊓ B :=
      inf_le_inf_right B hlt'.le
    have hle2 : (OrderDual.ofDual L₂).1 ⊔ B ≤ (OrderDual.ofDual L₁).1 ⊔ B :=
      sup_le_sup_right (a := (OrderDual.ofDual L₂).1) (b := (OrderDual.ofDual L₁).1) hlt'.le B
    by_cases heq1 : (OrderDual.ofDual L₂).1 ⊓ B = (OrderDual.ofDual L₁).1 ⊓ B
    · refine Prod.lt_iff.mpr (Or.inr
        ⟨OrderDual.toDual_le_toDual.mpr (Subtype.ext heq1).le, ?_⟩)
      refine lt_of_le_of_ne hle2 fun heq2 ↦ hlt'.ne ?_
      have heq2' : (OrderDual.ofDual L₂).1 ⊔ B = (OrderDual.ofDual L₁).1 ⊔ B :=
        (congrArg Subtype.val (OrderDual.toDual.injective (α := Set.Icc B C) heq2)).symm
      calc
        (OrderDual.ofDual L₂).1 = (OrderDual.ofDual L₂).1 ⊔ ((OrderDual.ofDual L₂).1 ⊓ B) :=
          sup_inf_self.symm
        _ = (OrderDual.ofDual L₂).1 ⊔ (B ⊓ (OrderDual.ofDual L₁).1) := by rw [heq1, inf_comm]
        _ = ((OrderDual.ofDual L₂).1 ⊔ B) ⊓ (OrderDual.ofDual L₁).1 :=
          (hyperideal_sup_inf_eq_of_le hlt'.le).symm
        _ = ((OrderDual.ofDual L₁).1 ⊔ B) ⊓ (OrderDual.ofDual L₁).1 := by rw [heq2']
        _ = (OrderDual.ofDual L₁).1 := inf_of_le_right le_sup_left
    · exact Prod.lt_iff.mpr (Or.inl ⟨lt_of_le_of_ne hle1 fun h ↦
        heq1 (congrArg Subtype.val
          (OrderDual.toDual.injective (α := Set.Icc A B) h)).symm, hle2⟩))
    (InvImage.wf φ Prod.wellFoundedLT)

lemma wellFoundedLT_Icc_top_of_Ici {B : Hyperideal R}
    (hB : WellFoundedLT (Set.Ici B)) : WellFoundedLT (Set.Icc B ⊤) := by
  let φ : Set.Icc B ⊤ → Set.Ici B := fun L ↦ ⟨L.1, L.2.1⟩
  exact Subrelation.wf (r := InvImage (· < ·) φ) (fun hlt ↦ hlt) (InvImage.wf φ hB)

lemma wellFoundedLT_Icc_span_insert {P J K : Hyperideal R} (y : R)
    (hJK : (K ⊔ Hyperideal.span ({y} : Set R)) * J ≤ P) (hPK : P ≤ K)
    (hK : WellFoundedLT (Set.Icc P K)) (hJ : WellFoundedLT (Set.Ici J)) :
    WellFoundedLT (Set.Icc P (K ⊔ Hyperideal.span ({y} : Set R))) := by
  let M : Hyperideal R := K ⊔ Hyperideal.span ({y} : Set R)
  let ann : Hyperideal R → Hyperideal R := fun L ↦
    { carrier := {r : R | r * y ∈ L ⊔ K}
      zero_mem' := by simp
      hadd_subset' := by
        rintro a b ha hb c hc
        have hmul : c * y ∈ (· * y) '' HyperAdd.hadd a b := ⟨c, hc, rfl⟩
        rw [NonUnitalKrasnerHyperring.hadd_mul] at hmul
        exact (L ⊔ K).hadd_subset ha hb hmul
      neg_mem' := by
        intro a ha
        change (-a) * y ∈ L ⊔ K
        rw [NonUnitalKrasnerHyperring.neg_mul]
        exact (L ⊔ K).neg_mem ha
      mul_left_mem' := fun r {a} ha ↦ by
        change (r * a) * y ∈ L ⊔ K
        rw [mul_assoc]
        exact (L ⊔ K).mul_left_mem r ha
      mul_right_mem' := fun {a} r ha ↦ by
        change (a * r) * y ∈ L ⊔ K
        rw [show (a * r) * y = (a * y) * r by ac_rfl]
        exact (L ⊔ K).mul_right_mem r ha }
  have hann_ge : ∀ L : Set.Icc P M, J ≤ ann L.1 := by
    intro L r hrJ
    change r * y ∈ L.1 ⊔ K
    refine (le_sup_left : L.1 ≤ L.1 ⊔ K) (L.2.1 (hJK ?_))
    refine Hyperideal.mem_mul_iff.mpr ⟨[(y, r)], List.cons_ne_nil _ _, fun p hp ↦ ?_, by
      simp [mul_comm]⟩
    rw [List.mem_singleton] at hp; subst hp
    exact ⟨(le_sup_right : Hyperideal.span ({y} : Set R) ≤ _)
      (Hyperideal.subset_span (Set.mem_singleton y)), hrJ⟩
  let φ : Set.Icc P M → Set.Icc P K × Set.Ici J := fun L ↦
    (⟨L.1 ⊓ K, le_inf L.2.1 hPK, inf_le_right⟩, ⟨ann L.1, hann_ge L⟩)
  exact Subrelation.wf (r := InvImage (· < ·) φ) (fun {L₁ L₂} hlt ↦ by
    have hle1 : L₁.1 ⊓ K ≤ L₂.1 ⊓ K := inf_le_inf_right K hlt.le
    have hle2 : ann L₁.1 ≤ ann L₂.1 := fun r hr ↦
      (sup_le_sup_right (a := L₁.1) (b := L₂.1) hlt.le K) hr
    by_cases heq1 : L₁.1 ⊓ K = L₂.1 ⊓ K
    · refine Prod.lt_iff.mpr (Or.inr ⟨(Subtype.ext heq1).le, lt_of_le_of_ne hle2 fun heq2 ↦
        hlt.ne (Subtype.ext ?_)⟩)
      have heq2' : ann L₁.1 = ann L₂.1 := congrArg Subtype.val heq2
      refine le_antisymm hlt.le fun z hzL₂ ↦ ?_
      rcases Hyperideal.mem_sup_iff.mp (L₂.2.2 hzL₂) with ⟨w, hwK, v, hvY, hzwv⟩
      obtain ⟨r, rfl⟩ := Hyperideal.mem_span_singleton.mp hvY
      have hry_L₂K : r * y ∈ L₂.1 ⊔ K := by
        have hry_mem : r * y ∈ HyperAdd.hadd (-w) z := (Polygroup.mem_hadd_rev hzwv).2
        exact (L₂.1 ⊔ K).hadd_subset ((L₂.1 ⊔ K).neg_mem ((le_sup_right : K ≤ L₂.1 ⊔ K) hwK))
          ((le_sup_left : L₂.1 ≤ L₂.1 ⊔ K) hzL₂) hry_mem
      have hr_ann : r ∈ ann L₁.1 := heq2' ▸ hry_L₂K
      rcases Hyperideal.mem_sup_iff.mp hr_ann with ⟨u, huL₁, w', hw'K, hry_uw'⟩
      have hz_right : z ∈ haddRight (HyperAdd.hadd w u) w' := by
        rw [Polygroup.hadd_assoc]
        exact mem_haddLeft_iff.mpr ⟨r * y, hry_uw', hzwv⟩
      rcases mem_haddRight_iff.mp hz_right with ⟨v', hv', hzv'w'⟩
      rw [AddCanonicalHypergroup.hadd_comm] at hv'
      have hz_left : z ∈ haddLeft u (HyperAdd.hadd w w') := by
        rw [← Polygroup.hadd_assoc]
        exact mem_haddRight_iff.mpr ⟨v', hv', hzv'w'⟩
      rcases mem_haddLeft_iff.mp hz_left with ⟨q, hq', hzuq⟩
      have hqK : q ∈ K := K.hadd_subset hwK hw'K hq'
      have hqL₂ : q ∈ L₂.1 :=
        L₂.1.hadd_subset (L₂.1.neg_mem (hlt.le huL₁)) hzL₂ (Polygroup.mem_hadd_rev hzuq).2
      have hqL₁ : q ∈ L₁.1 := (heq1.ge (⟨hqL₂, hqK⟩ : q ∈ L₂.1 ⊓ K)).1
      exact L₁.1.hadd_subset huL₁ hqL₁ hzuq
    · exact Prod.lt_iff.mpr (Or.inl ⟨lt_of_le_of_ne hle1
        (fun h ↦ heq1 (congrArg Subtype.val h)), hle2⟩))
    (InvImage.wf φ Prod.wellFoundedLT)

private lemma hyperideal_mul_mono_left {I₁ I₂ J : Hyperideal R} (hI : I₁ ≤ I₂) :
    I₁ * J ≤ I₂ * J := by
  rintro z ⟨l, hne, hl, hzl⟩
  exact Hyperideal.mem_mul_iff.mpr ⟨l, hne, fun p hp ↦ ⟨hI (hl p hp).1, (hl p hp).2⟩, hzl⟩

private lemma hyperideal_mul_mono_right {I J₁ J₂ : Hyperideal R} (hJ : J₁ ≤ J₂) :
    I * J₁ ≤ I * J₂ := by
  rintro z ⟨l, hne, hl, hzl⟩
  exact Hyperideal.mem_mul_iff.mpr ⟨l, hne, fun p hp ↦ ⟨(hl p hp).1, hJ (hl p hp).2⟩, hzl⟩

private lemma hyperideal_mul_mono {I₁ I₂ J₁ J₂ : Hyperideal R} (hI : I₁ ≤ I₂) (hJ : J₁ ≤ J₂) :
    I₁ * J₁ ≤ I₂ * J₂ :=
  (hyperideal_mul_mono_left hI).trans (hyperideal_mul_mono_right hJ)

private lemma hyperideal_mul_assoc (I J K : Hyperideal R) : (I * J) * K = I * (J * K) := by
  refine le_antisymm ?_ ?_
  · rintro z ⟨l, _, hl, hzl⟩
    refine (I * (J * K)).haddList_subset (fun w hw ↦ ?_) hzl
    rcases List.mem_map.mp hw with ⟨⟨a, c⟩, hp, rfl⟩
    rcases Hyperideal.mem_mul_iff.mp (hl (a, c) hp).1 with ⟨l', _, hl', hal'⟩
    have hcK : c ∈ K := (hl (a, c) hp).2
    have hmul_in : a * c ∈ (· * c) '' haddList (l'.map fun p ↦ p.1 * p.2) := ⟨a, hal', rfl⟩
    rw [NonUnitalKrasnerHyperring.image_mul_right_haddList] at hmul_in
    refine (I * (J * K)).haddList_subset (fun u hu ↦ ?_) hmul_in
    rcases List.mem_map.mp hu with ⟨y, hy, rfl⟩
    rcases List.mem_map.mp hy with ⟨⟨x₁, x₂⟩, hp', rfl⟩
    rw [mul_assoc]
    refine Hyperideal.mem_mul_iff.mpr
      ⟨[(x₁, x₂ * c)], List.cons_ne_nil _ _, fun q hq ↦ ?_, by simp⟩
    rw [List.mem_singleton] at hq; subst hq
    refine ⟨(hl' (x₁, x₂) hp').1, Hyperideal.mem_mul_iff.mpr
      ⟨[(x₂, c)], List.cons_ne_nil _ _, fun q' hq' ↦ ?_, by simp⟩⟩
    rw [List.mem_singleton] at hq'; subst hq'
    exact ⟨(hl' (x₁, x₂) hp').2, hcK⟩
  · rintro z ⟨l, _, hl, hzl⟩
    refine ((I * J) * K).haddList_subset (fun w hw ↦ ?_) hzl
    rcases List.mem_map.mp hw with ⟨⟨a, b⟩, hp, rfl⟩
    have haI : a ∈ I := (hl (a, b) hp).1
    rcases Hyperideal.mem_mul_iff.mp (hl (a, b) hp).2 with ⟨l', _, hl', hbl'⟩
    have hmul_in : a * b ∈ (a * ·) '' haddList (l'.map fun p ↦ p.1 * p.2) := ⟨b, hbl', rfl⟩
    rw [NonUnitalKrasnerHyperring.image_mul_left_haddList] at hmul_in
    refine ((I * J) * K).haddList_subset (fun u hu ↦ ?_) hmul_in
    rcases List.mem_map.mp hu with ⟨y, hy, rfl⟩
    rcases List.mem_map.mp hy with ⟨⟨x₂, x₃⟩, hp', rfl⟩
    rw [← mul_assoc]
    refine Hyperideal.mem_mul_iff.mpr
      ⟨[(a * x₂, x₃)], List.cons_ne_nil _ _, fun q hq ↦ ?_, by simp⟩
    rw [List.mem_singleton] at hq; subst hq
    refine ⟨Hyperideal.mem_mul_iff.mpr
      ⟨[(a, x₂)], List.cons_ne_nil _ _, fun q' hq' ↦ ?_, by simp⟩, (hl' (x₂, x₃) hp').2⟩
    rw [List.mem_singleton] at hq'; subst hq'
    exact ⟨haI, (hl' (x₂, x₃) hp').1⟩

private def idealPow (I : Hyperideal R) : ℕ → Hyperideal R
  | 0 => ⊤
  | n + 1 => I * idealPow I n

private lemma idealPow_zero (I : Hyperideal R) : idealPow I 0 = ⊤ := rfl
private lemma idealPow_succ (I : Hyperideal R) (n : ℕ) :
    idealPow I (n + 1) = I * idealPow I n :=
  rfl

private lemma idealPow_succ' (I : Hyperideal R) (n : ℕ) :
    idealPow I (n + 1) = idealPow I n * I := by
  induction n with
  | zero =>
    rw [idealPow_succ, idealPow_zero]
    refine le_antisymm ?_ ?_
    · rintro z ⟨l, _, hl, hzl⟩
      refine (⊤ * I).haddList_subset (fun w hw ↦ ?_) hzl
      rcases List.mem_map.mp hw with ⟨p, hp, rfl⟩
      rw [mul_comm]
      refine Hyperideal.mem_mul_iff.mpr
        ⟨[(p.2, p.1)], List.cons_ne_nil _ _, fun q hq ↦ ?_, by simp⟩
      rw [List.mem_singleton] at hq; subst hq
      exact ⟨(hl p hp).2, (hl p hp).1⟩
    · rintro z ⟨l, _, hl, hzl⟩
      refine (I * ⊤).haddList_subset (fun w hw ↦ ?_) hzl
      rcases List.mem_map.mp hw with ⟨p, hp, rfl⟩
      rw [mul_comm]
      refine Hyperideal.mem_mul_iff.mpr
        ⟨[(p.2, p.1)], List.cons_ne_nil _ _, fun q hq ↦ ?_, by simp⟩
      rw [List.mem_singleton] at hq; subst hq
      exact ⟨(hl p hp).2, (hl p hp).1⟩
  | succ d ih =>
    calc
      idealPow I (d + 2) = I * idealPow I (d + 1) := rfl
      _ = I * (idealPow I d * I) := by rw [ih]
      _ = (I * idealPow I d) * I := (hyperideal_mul_assoc I (idealPow I d) I).symm
      _ = idealPow I (d + 1) * I := rfl

lemma wellFoundedLT_Icc_of_annihilated {P J : Hyperideal R} (hNoeth : Hyperideal.IsNoetherian R)
    (_hPJ : P ≤ J) (hJ : WellFoundedLT (Set.Ici J)) :
    ∀ I : Hyperideal R, P ≤ I → I * J ≤ P → WellFoundedLT (Set.Icc P I) := by
  classical
  intro I hPI hIJ
  obtain ⟨s, hs⟩ := (isNoetherian_iff_exists_finset_span.mp hNoeth) I
  have hI_eq : P ⊔ Hyperideal.span (s : Set R) = I := by
    rw [hs]; exact sup_of_le_right hPI
  rw [← hI_eq] at hIJ ⊢
  clear hPI hI_eq hs I
  induction s using Finset.induction_on with
  | empty =>
    have hemp : Hyperideal.span ((∅ : Finset R) : Set R) = ⊥ :=
      eq_bot_iff.mpr (Hyperideal.span_le.mpr (by simp))
    rw [hemp, sup_bot_eq]
    exact WellFounded.intro fun (L : Set.Icc P P) ↦
      ⟨L, fun (L' : Set.Icc P P) hlt ↦ by
        have hle : L.1 ≤ L'.1 := le_trans L.2.2 L'.2.1
        exact False.elim (not_le_of_gt (Subtype.coe_lt_coe.mpr hlt) hle)⟩
  | @insert y s' _ ih =>
    rw [Finset.coe_insert, Set.insert_eq, hyperideal_span_union,
      sup_comm (a := Hyperideal.span {y}), ← sup_assoc] at hIJ ⊢
    have hsub_IJ : (P ⊔ Hyperideal.span (s' : Set R)) * J ≤ P :=
      le_trans (hyperideal_mul_mono_left le_sup_left) hIJ
    exact wellFoundedLT_Icc_span_insert y hIJ le_sup_left (ih hsub_IJ) hJ

lemma isArtinian_of_isNoetherian_of_krullDim_le_zero
    (hNoeth : Hyperideal.IsNoetherian R) (hdim : KrasnerSpectrum.krullDim R ≤ 0) :
    Hyperideal.IsArtinian R := by
  let Bad : Set (Hyperideal R) := {P : Hyperideal R | ¬ WellFoundedLT (Set.Ici P)}
  by_contra hnotArt
  have hbot_bad : (⊥ : Hyperideal R) ∈ Bad := by
    intro hwf
    apply hnotArt
    refine WellFounded.intro fun I ↦ ?_
    have hacc := hwf.apply ⟨I, Set.mem_Ici.mpr bot_le⟩
    generalize hX : (⟨I, Set.mem_Ici.mpr bot_le⟩ : Set.Ici (⊥ : Hyperideal R)) = X at hacc
    revert I
    induction hacc with
    | intro X _ ih =>
      intro I hX
      subst hX
      refine ⟨I, fun L hlt ↦ ih ⟨L, Set.mem_Ici.mpr bot_le⟩ hlt L rfl⟩
  let BadDual : Set (Hyperideal R)ᵒᵈ := OrderDual.toDual '' Bad
  have hBadDual_ne : BadDual.Nonempty := ⟨OrderDual.toDual ⊥, ⊥, hbot_bad, rfl⟩
  let P : Hyperideal R := OrderDual.ofDual (WellFounded.min hNoeth BadDual hBadDual_ne)
  have hP_mem_dual : OrderDual.toDual P ∈ BadDual := WellFounded.min_mem hNoeth BadDual hBadDual_ne
  have hP_bad : P ∈ Bad := by
    rcases hP_mem_dual with ⟨P', hP'Bad, hP'eq⟩
    exact (OrderDual.toDual.injective hP'eq) ▸ hP'Bad
  have hP_not_bad_of_gt : ∀ Q : Hyperideal R, P < Q → WellFoundedLT (Set.Ici Q) := by
    intro Q hPQ
    by_contra hQ_bad
    have hQ_mem : OrderDual.toDual Q ∈ BadDual := ⟨Q, hQ_bad, rfl⟩
    exact WellFounded.not_lt_min hNoeth BadDual hQ_mem hPQ
  have hP_ne_top : P ≠ ⊤ := by
    intro htop
    apply hP_bad
    rw [htop]
    exact WellFounded.intro fun (L : Set.Ici (⊤ : Hyperideal R)) ↦
      ⟨L, fun (L' : Set.Ici (⊤ : Hyperideal R)) hlt ↦ by
        have hle : L.1 ≤ L'.1 := le_trans (le_top : L.1 ≤ ⊤) L'.2
        exact False.elim (not_le_of_gt (Subtype.coe_lt_coe.mpr hlt) hle)⟩
  have hP_prime : P.IsPrime := by
    refine ⟨hP_ne_top, fun {I J} hIJ ↦ ?_⟩
    by_contra! hnot
    have hPI : P < P ⊔ I := lt_of_le_of_ne le_sup_left fun h ↦ hnot.1 (h ▸ le_sup_right)
    have hPJ : P < P ⊔ J := lt_of_le_of_ne le_sup_left fun h ↦ hnot.2 (h ▸ le_sup_right)
    have hwf_PI : WellFoundedLT (Set.Ici (P ⊔ I)) := hP_not_bad_of_gt _ hPI
    have hwf_PJ : WellFoundedLT (Set.Ici (P ⊔ J)) := hP_not_bad_of_gt _ hPJ
    have hmul_le : (P ⊔ I) * (P ⊔ J) ≤ P := by
      rintro z ⟨l, _, hl, hzl⟩
      refine P.haddList_subset (fun w hw ↦ ?_) hzl
      rcases List.mem_map.mp hw with ⟨p, hp, rfl⟩
      rcases Hyperideal.mem_sup_iff.mp (hl p hp).1 with ⟨a₁, ha₁P, b₁, hb₁I, hp1⟩
      rcases Hyperideal.mem_sup_iff.mp (hl p hp).2 with ⟨a₂, ha₂P, b₂, hb₂J, hp2⟩
      have hmul1 : p.1 * p.2 ∈ (p.1 * ·) '' HyperAdd.hadd a₂ b₂ := ⟨p.2, hp2, rfl⟩
      rw [NonUnitalKrasnerHyperring.mul_hadd] at hmul1
      refine P.hadd_subset (P.mul_left_mem p.1 ha₂P) ?_ hmul1
      have hmul2 : p.1 * b₂ ∈ (· * b₂) '' HyperAdd.hadd a₁ b₁ := ⟨p.1, hp1, rfl⟩
      rw [NonUnitalKrasnerHyperring.hadd_mul] at hmul2
      refine P.hadd_subset (P.mul_right_mem b₂ ha₁P) (hIJ ?_) hmul2
      refine Hyperideal.mem_mul_iff.mpr ⟨[(b₁, b₂)], List.cons_ne_nil _ _, fun q hq ↦ ?_, by simp⟩
      rw [List.mem_singleton] at hq; subst hq; exact ⟨hb₁I, hb₂J⟩
    have hwf_Icc := wellFoundedLT_Icc_of_annihilated hNoeth hPJ.le hwf_PJ (P ⊔ I) hPI.le hmul_le
    have hwf_split := wellFoundedLT_Icc_of_split hPI.le le_top hwf_Icc
      (wellFoundedLT_Icc_top_of_Ici hwf_PI)
    apply hP_bad
    refine WellFounded.intro fun (L : Set.Ici P) ↦ ?_
    have hacc := hwf_split.apply ⟨L.1, L.2, le_top⟩
    generalize hX : (⟨L.1, L.2, le_top⟩ : Set.Icc P ⊤) = X at hacc
    revert L
    induction hacc with
    | intro X _ ih =>
      intro L hX
      subst hX
      refine ⟨L, fun (L' : Set.Ici P) hlt ↦ ih ⟨L'.1, L'.2, le_top⟩ hlt L' rfl⟩
  have hP_max : P.IsMaximal := by
    have hmax_spec := Order.krullDim_nonpos_iff_forall_isMax.mp hdim (⟨P, hP_prime⟩ : Spec R)
    refine ⟨hP_ne_top, fun M hPM ↦ ?_⟩
    by_contra hM_top
    obtain ⟨N, hN, hMN⟩ := Hyperideal.exists_le_isMaximal hM_top
    have hPN_lt : (⟨P, hP_prime⟩ : Spec R) < ⟨N, hN.isPrime⟩ :=
      lt_of_le_of_ne (le_trans (a := P) (b := M) (c := N) hPM.le hMN) fun heq ↦ by
        have hPN_eq : P = N := congrArg KrasnerSpectrum.asHyperideal heq
        subst hPN_eq
        exact absurd (lt_of_lt_of_le hPM hMN) (lt_irrefl P)
    exact (hmax_spec hPN_lt.le).not_gt hPN_lt
  apply hP_bad
  refine WellFounded.intro fun (L : Set.Ici P) ↦ ⟨L, fun (L' : Set.Ici P) hlt ↦ ?_⟩
  have hL_top : L.1 = ⊤ := hP_max.2 L.1 (lt_of_le_of_ne L.2 fun heq ↦
    ne_of_lt (lt_of_le_of_lt L'.2 (Subtype.coe_lt_coe.mpr hlt)) heq)
  have hL'_eq : L'.1 = P := le_antisymm (by
    by_contra hnot
    exact hlt.ne (Subtype.ext
      ((hP_max.2 L'.1 (lt_of_le_of_ne L'.2 fun h ↦ hnot (h ▸ le_rfl))).trans hL_top.symm))) L'.2
  have hL'_sub : L' = ⟨P, Set.mem_Ici.mpr le_rfl⟩ := Subtype.ext hL'_eq
  subst hL'_sub
  exact ⟨⟨P, Set.mem_Ici.mpr le_rfl⟩, fun (L'' : Set.Ici P) hlt' ↦
    False.elim (not_lt_of_ge L''.2 (Subtype.coe_lt_coe.mpr hlt'))⟩

lemma mul_span_singleton_subset_range_mul (I : Hyperideal R) (x : R) :
    ((I * Hyperideal.span ({x} : Set R) : Hyperideal R) : Set R) ⊆
      {z : R | ∃ u ∈ I, z = u * x} := by
  let H : Hyperideal R :=
    { carrier := {z : R | ∃ u ∈ I, z = u * x}
      zero_mem' := ⟨0, I.zero_mem, (zero_mul x).symm⟩
      hadd_subset' := by
        rintro _ _ ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, rfl⟩ z hz
        rw [← NonUnitalKrasnerHyperring.hadd_mul] at hz
        rcases hz with ⟨u, hu, rfl⟩
        exact ⟨u, I.hadd_subset hu₁ hu₂ hu, rfl⟩
      neg_mem' := by
        rintro _ ⟨u, hu, rfl⟩
        exact ⟨-u, I.neg_mem hu, (NonUnitalKrasnerHyperring.neg_mul u x).symm⟩
      mul_left_mem' := by
        rintro r _ ⟨u, hu, rfl⟩
        exact ⟨r * u, I.mul_left_mem r hu, (mul_assoc r u x).symm⟩
      mul_right_mem' := by
        rintro _ r ⟨u, hu, rfl⟩
        exact ⟨u * r, I.mul_right_mem r hu, show (u * x) * r = (u * r) * x by ac_rfl⟩ }
  have hle : I * Hyperideal.span ({x} : Set R) ≤ H := by
    rintro z ⟨l, _, hl, hzl⟩
    refine H.haddList_subset (fun w hw ↦ ?_) hzl
    rcases List.mem_map.mp hw with ⟨p, hp, rfl⟩
    obtain ⟨r, hr⟩ := Hyperideal.mem_span_singleton.mp (hl p hp).2
    exact ⟨p.1 * r, I.mul_right_mem r (hl p hp).1, by rw [← hr, mul_assoc]⟩
  exact fun _ hz ↦ hle hz

private lemma haddList_cons_poly {H : Type*} [Polygroup H] (y : H) (tl : List H) :
    haddList (y :: tl) = haddLeft y (haddList tl) := by
  cases tl with
  | nil => rw [haddList_singleton, haddList_nil, haddLeft_singleton, Polygroup.hadd_zero]
  | cons z zs => exact haddList_cons_cons y z zs

lemma wellFoundedGT_Icc_of_isArtinian_of_annihilated (hArt : Hyperideal.IsArtinian R)
    {M I J : Hyperideal R} (hM : M.IsMaximal) (_hJI : J ≤ I) (hMIJ : M * I ≤ J) :
    WellFoundedGT (Set.Icc J I) := by
  classical
  by_contra hnot
  let NonAcc : Type u := {X : Set.Icc J I // ¬ Acc (· > ·) X}
  have hNonAcc_ne : Nonempty NonAcc := by
    by_contra hemp
    apply hnot
    refine WellFounded.intro fun (X : Set.Icc J I) ↦ ?_
    by_contra hX
    exact hemp ⟨⟨X, hX⟩⟩
  obtain ⟨X₀⟩ := hNonAcc_ne
  have hex_step : ∀ X : NonAcc, ∃ Y : NonAcc, X.1 < Y.1 := by
    intro X
    by_contra! hall
    apply X.2
    exact Acc.intro X.1 fun Y (hlt : X.1 < Y) ↦ by
      by_contra hY
      exact hall ⟨Y, hY⟩ hlt
  choose next hnext using hex_step
  let Lsub : ℕ → NonAcc := Nat.rec X₀ fun _ ih ↦ next ih
  let L : ℕ → Set.Icc J I := fun n ↦ (Lsub n).1
  have hL_lt : ∀ n : ℕ, L n < L (n + 1) := fun n ↦ hnext (Lsub n)
  have hL_mono : Monotone (fun n ↦ (L n).1) :=
    monotone_nat_of_le_succ fun n ↦ (hL_lt n).le
  have hex_x : ∀ n : ℕ, ∃ x ∈ (L (n + 1)).1, x ∉ (L n).1 := fun n ↦
    IsConcreteLE.exists_of_lt (hL_lt n)
  choose x hx_succ hx_not using hex_x
  let C : ℕ → Hyperideal R := fun n ↦
    J ⊔ ⨆ m : ℕ, Hyperideal.span ({x (n + m)} : Set R)
  have hC_anti : ∀ n : ℕ, C (n + 1) ≤ C n := by
    intro n
    refine sup_le le_sup_left (le_trans (iSup_le fun m ↦ ?_) le_sup_right)
    have heq_idx : n + 1 + m = n + (m + 1) := by omega
    rw [heq_idx]
    exact le_iSup (fun d : ℕ ↦ Hyperideal.span ({x (n + d)} : Set R)) (m + 1)
  obtain ⟨N, hN_eq⟩ := exists_eq_succ_of_wellFoundedLT hArt C hC_anti
  have hxN_mem : x N ∈ C (N + 1) := by
    rw [hN_eq]
    refine (le_sup_right : (⨆ m : ℕ, Hyperideal.span ({x (N + m)} : Set R)) ≤ C N) ?_
    exact le_iSup (fun m : ℕ ↦ Hyperideal.span ({x (N + m)} : Set R)) 0
      (Hyperideal.subset_span (Set.mem_singleton (x N)))
  rcases Hyperideal.mem_sup_iff.mp hxN_mem with ⟨j, hjJ, w, hwSup, hxN_jw⟩
  rcases Hyperideal.mem_iSup_iff.mp hwSup with ⟨l, hl, hwl⟩
  choose idx hidx using hl
  let M_off : ℕ := (l.attach.map fun a ↦ idx a.1 a.2).foldr max 0
  let K : ℕ := N + 1 + M_off
  have h0_mem_ys : (0 : R) ∈ haddList (((-1 : R) * x N) :: j :: l) := by
    rw [neg_one_mul, haddList_cons_poly, haddList_cons_poly, mem_haddLeft_iff]
    exact ⟨x N, mem_haddLeft_iff.mpr ⟨w, hwl, hxN_jw⟩, Polygroup.zero_mem_neg_hadd (x N)⟩
  have hcompress : ∀ (d : ℕ) (ys : List R),
      ∃ ys' : List R,
        (∀ y ∈ ys', y ∈ ys) ∧
        (∀ y ∈ ys', ∀ r : R, y ≠ r * x d) ∧
        ∀ z ∈ haddList ys, ∃ w' ∈ haddList ys', ∃ r_sum : R,
          z ∈ HyperAdd.hadd w' (r_sum * x d) := by
    intro d ys
    induction ys with
    | nil =>
      refine ⟨[], by simp, by simp, fun z hz ↦ ?_⟩
      rw [haddList_nil, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨0, by simp, 0, by simp⟩
    | cons y tl ih =>
      obtain ⟨ys', hys'_sub, hys'_not, hsum⟩ := ih
      by_cases hy_eq : ∃ r₁ : R, y = r₁ * x d
      · rcases hy_eq with ⟨r₁, rfl⟩
        refine ⟨ys', fun u hu ↦ List.mem_cons_of_mem _ (hys'_sub u hu),
          hys'_not, fun z hz ↦ ?_⟩
        rw [haddList_cons_poly, mem_haddLeft_iff] at hz
        rcases hz with ⟨v, hv, hzyv⟩
        obtain ⟨w', hw', r_sum, hvw'⟩ := hsum v hv
        have hz_right : z ∈ haddRight (HyperAdd.hadd (r₁ * x d) w') (r_sum * x d) := by
          rw [Polygroup.hadd_assoc]
          exact mem_haddLeft_iff.mpr ⟨v, hvw', hzyv⟩
        rcases mem_haddRight_iff.mp hz_right with ⟨u, hu, hzu⟩
        rw [AddCanonicalHypergroup.hadd_comm] at hu
        have hz_left : z ∈ haddLeft w' (HyperAdd.hadd (r₁ * x d) (r_sum * x d)) := by
          rw [← Polygroup.hadd_assoc]
          exact mem_haddRight_iff.mpr ⟨u, hu, hzu⟩
        rcases mem_haddLeft_iff.mp hz_left with ⟨s, hs, hzw's⟩
        have hs' : s ∈ (· * x d) '' HyperAdd.hadd r₁ r_sum := by
          rw [NonUnitalKrasnerHyperring.hadd_mul]
          exact hs
        rcases hs' with ⟨r', _, rfl⟩
        exact ⟨w', hw', r', hzw's⟩
      · push Not at hy_eq
        refine ⟨y :: ys',
          fun u hu ↦ (List.mem_cons.mp hu).elim (fun h ↦ h ▸ List.mem_cons_self)
            (fun h ↦ List.mem_cons_of_mem _ (hys'_sub u h)),
          fun u hu r ↦ (List.mem_cons.mp hu).elim (fun h ↦ h ▸ hy_eq r)
            (fun h ↦ hys'_not u h r),
          fun z hz ↦ ?_⟩
        rw [haddList_cons_poly, mem_haddLeft_iff] at hz
        rcases hz with ⟨v, hv, hzyv⟩
        obtain ⟨w', hw', r_sum, hvw'⟩ := hsum v hv
        have hz_right : z ∈ haddRight (HyperAdd.hadd y w') (r_sum * x d) := by
          rw [Polygroup.hadd_assoc]
          exact mem_haddLeft_iff.mpr ⟨v, hvw', hzyv⟩
        rcases mem_haddRight_iff.mp hz_right with ⟨u, hu, hzu⟩
        refine ⟨u, ?_, r_sum, hzu⟩
        rw [haddList_cons_poly, mem_haddLeft_iff]
        exact ⟨w', hw', hu⟩
  have hr_mem_M : ∀ (d : ℕ) (r : R), r * x d ∈ (L d).1 → r ∈ M := by
    intro d r hrxLd
    by_contra hr_not_M
    have hM_sup : M ⊔ Hyperideal.span ({r} : Set R) = ⊤ :=
      hM.2 _ (lt_of_le_of_ne le_sup_left fun heq ↦
        hr_not_M (heq ▸ (le_sup_right : Hyperideal.span ({r} : Set R) ≤ _)
          (Hyperideal.subset_span (Set.mem_singleton r))))
    rcases Hyperideal.mem_sup_iff.mp (hM_sup ▸ trivial : (1 : R) ∈ M ⊔ Hyperideal.span {r}) with
      ⟨m, hmM, v, hv, h1mv⟩
    obtain ⟨u, rfl⟩ := Hyperideal.mem_span_singleton.mp hv
    have hx_in : x d ∈ (· * x d) '' HyperAdd.hadd m (u * r) := ⟨1, h1mv, one_mul (x d)⟩
    rw [NonUnitalKrasnerHyperring.hadd_mul, mul_assoc] at hx_in
    have hmx_Ld : m * x d ∈ (L d).1 := (L d).2.1 (hMIJ (by
      refine Hyperideal.mem_mul_iff.mpr ⟨[(m, x d)], List.cons_ne_nil _ _, fun p hp ↦ ?_, by simp⟩
      rw [List.mem_singleton] at hp; subst hp; exact ⟨hmM, (L (d + 1)).2.2 (hx_succ d)⟩))
    exact hx_not d ((L d).1.hadd_subset hmx_Ld ((L d).1.mul_left_mem u hrxLd) hx_in)
  let D : ℕ := M_off + 1
  have hex_down : ∀ k : ℕ, k ≤ D → ∃ ws : List R,
      (0 : R) ∈ haddList (((-1 : R) * x N) :: ws) ∧
      ∀ y ∈ ws, y ∈ J ∨ ∃ m : ℕ, N + 1 ≤ m ∧ m ≤ N + (D - k) ∧ ∃ r : R, y = r * x m := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨j :: l, h0_mem_ys, fun y hy ↦ ?_⟩
      rcases List.mem_cons.mp hy with rfl | hyl
      · exact Or.inl hjJ
      · obtain ⟨r, hr⟩ := Hyperideal.mem_span_singleton.mp (hidx y hyl)
        have hidx_le : idx y hyl ≤ M_off := by
          have hmem_map : idx y hyl ∈ l.attach.map fun a ↦ idx a.1 a.2 :=
            List.mem_map.mpr ⟨⟨y, hyl⟩, List.mem_attach l ⟨y, hyl⟩, rfl⟩
          clear hidx hwl h0_mem_ys
          dsimp only [M_off]
          generalize (l.attach.map fun a ↦ idx a.1 a.2) = ns at hmem_map ⊢
          induction ns with
          | nil => cases hmem_map
          | cons a tl ih =>
            rw [List.mem_cons] at hmem_map
            rcases hmem_map with rfl | htl
            · exact le_max_left _ _
            · exact le_trans (ih htl) (le_max_right _ _)
        refine Or.inr ⟨N + 1 + idx y hyl, Nat.le_add_right _ _, ?_, r, hr.symm⟩
        dsimp only [D]; omega
    | succ k ih =>
      intro hkD
      obtain ⟨ws, h0_ws, hws_bound⟩ := ih (Nat.le_of_succ_le hkD)
      let d : ℕ := N + (D - k)
      have hd_ge : N + 1 ≤ d := by dsimp only [d]; omega
      obtain ⟨ws', hws'_sub, hws'_not, hcomp⟩ := hcompress d ws
      rw [haddList_cons_poly, mem_haddLeft_iff] at h0_ws
      rcases h0_ws with ⟨z, hz_ws, h0_nz⟩
      obtain ⟨w', hw', r_sum, hz_wr⟩ := hcomp z hz_ws
      have hws'_in_Ld : ∀ y ∈ ws', y ∈ (L d).1 := by
        intro y hy
        rcases hws_bound y (hws'_sub y hy) with hyJ | ⟨m, _, hm2, r, rfl⟩
        · exact (L d).2.1 hyJ
        · have hm_lt : m < d := by
            rcases Nat.lt_or_eq_of_le hm2 with hlt | hmd
            · exact hlt
            · subst hmd
              exact absurd rfl (hws'_not (r * x d) hy r)
          exact (L d).1.mul_left_mem r (hL_mono (Nat.succ_le_of_lt hm_lt) (hx_succ m))
      have hw'_in_Ld : w' ∈ (L d).1 := (L d).1.haddList_subset hws'_in_Ld hw'
      have hnxN_in_Ld : (-1 : R) * x N ∈ (L d).1 := by
        rw [neg_one_mul]
        exact (L d).1.neg_mem (hL_mono hd_ge (hx_succ N))
      have hz_in_Ld : z ∈ (L d).1 := by
        have hz_eq : z = -((-1 : R) * x N) := Polygroup.zero_mem_hadd_iff.mp h0_nz
        rw [hz_eq]
        exact (L d).1.neg_mem hnxN_in_Ld
      have hrxd_in_Ld : r_sum * x d ∈ (L d).1 := by
        have hr_mem : r_sum * x d ∈ HyperAdd.hadd (-w') z := (Polygroup.mem_hadd_rev hz_wr).2
        exact (L d).1.hadd_subset ((L d).1.neg_mem hw'_in_Ld) hz_in_Ld hr_mem
      have hrM : r_sum ∈ M := hr_mem_M d r_sum hrxd_in_Ld
      have hrxd_J : r_sum * x d ∈ J := hMIJ (by
        refine Hyperideal.mem_mul_iff.mpr
          ⟨[(r_sum, x d)], List.cons_ne_nil _ _, fun p hp ↦ ?_, by simp⟩
        rw [List.mem_singleton] at hp; subst hp; exact ⟨hrM, (L (d + 1)).2.2 (hx_succ d)⟩)
      refine ⟨(r_sum * x d) :: ws', ?_, ?_⟩
      · rw [haddList_cons_poly, mem_haddLeft_iff]
        refine ⟨z, ?_, h0_nz⟩
        rw [haddList_cons_poly, mem_haddLeft_iff]
        refine ⟨w', hw', ?_⟩
        rw [AddCanonicalHypergroup.hadd_comm]
        exact hz_wr
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact Or.inl hrxd_J
        · rcases hws_bound y (hws'_sub y hy') with hyJ | ⟨m, hm1, hm2, r, rfl⟩
          · exact Or.inl hyJ
          · have hm_lt : m < d := by
              rcases Nat.lt_or_eq_of_le hm2 with hlt | hmd
              · exact hlt
              · subst hmd
                exact absurd rfl (hws'_not (r * x d) hy' r)
            refine Or.inr ⟨m, hm1, ?_, r, rfl⟩
            dsimp only [d] at hm_lt; omega
  obtain ⟨ws_end, h0_end, hws_end⟩ := hex_down D le_rfl
  have hws_end_in_LN : ∀ y ∈ ws_end, y ∈ (L N).1 := by
    intro y hy
    rcases hws_end y hy with hyJ | ⟨m, hm1, hm2, _, _⟩
    · exact (L N).2.1 hyJ
    · omega
  rw [haddList_cons_poly, mem_haddLeft_iff] at h0_end
  rcases h0_end with ⟨w_end, hw_end, h0_final⟩
  have hxN_in_LN : x N ∈ (L N).1 := by
    have h1 : x N = w_end := by
      have h2 := Polygroup.zero_mem_hadd_iff.mp h0_final
      rw [neg_one_mul, neg_neg] at h2
      exact h2.symm
    rw [h1]
    exact (L N).1.haddList_subset hws_end_in_LN hw_end
  exact hx_not N hxN_in_LN

private def replicateAppend {α : Type*} : ℕ → List α → List α
  | 0, _ => []
  | n + 1, l => l ++ replicateAppend n l

private lemma idealListProd_append (l₁ l₂ : List (Hyperideal R)) :
    idealListProd (l₁ ++ l₂) = idealListProd l₁ * idealListProd l₂ := by
  induction l₁ with
  | nil =>
    rw [List.nil_append, idealListProd]
    refine le_antisymm ?_ ?_
    · intro z hz
      refine Hyperideal.mem_mul_iff.mpr
        ⟨[(1, z)], List.cons_ne_nil _ _, fun q hq ↦ ?_, by simp⟩
      rw [List.mem_singleton] at hq; subst hq; exact ⟨trivial, hz⟩
    · rintro z ⟨l, _, hl, hzl⟩
      refine (idealListProd l₂).haddList_subset (fun w hw ↦ ?_) hzl
      rcases List.mem_map.mp hw with ⟨p, hp, rfl⟩
      exact (idealListProd l₂).mul_left_mem p.1 (hl p hp).2
  | cons a tl ih =>
    rw [List.cons_append, idealListProd, idealListProd, ih, hyperideal_mul_assoc]

lemma isNoetherian_of_isArtinian (hArt : Hyperideal.IsArtinian R) :
    Hyperideal.IsNoetherian R := by
  classical
  obtain ⟨sMax, hsMax⟩ := exists_finset_mSpec_of_isArtinian hArt
  have hnil_eq : Hyperideal.nilradical R = ⨅ M ∈ sMax, M.asHyperideal := by
    rw [Hyperideal.nilradical_eq_sInf]
    refine le_antisymm ?_ ?_
    · refine le_iInf fun M ↦ le_iInf fun _ ↦ sInf_le M.isMaximal.isPrime
    · refine le_sInf fun P hP ↦ ?_
      have hPmax := isMaximal_of_isArtinian_isPrime hArt hP
      exact iInf₂_le (⟨P, hPmax⟩ : mSpec R) (hsMax ⟨P, hPmax⟩)
  let pChain : ℕ → Hyperideal R := fun n ↦ idealPow (Hyperideal.nilradical R) n
  have hpChain_mono : ∀ n : ℕ, pChain (n + 1) ≤ pChain n := by
    intro n
    dsimp only [pChain]
    rw [idealPow_succ]
    exact Hyperideal.mul_le_inf.trans inf_le_right
  obtain ⟨k, hk⟩ := exists_eq_succ_of_wellFoundedLT hArt pChain hpChain_mono
  have hnil_pow : idealPow (Hyperideal.nilradical R) k =
      idealPow (Hyperideal.nilradical R) (k + 1) := hk.symm
  have hnil_nilp : idealPow (Hyperideal.nilradical R) k = ⊥ := by
    by_contra hne_bot
    let Bad : Set (Hyperideal R) := {J | idealPow (Hyperideal.nilradical R) k * J ≠ ⊥}
    have hne_bad : Bad.Nonempty := ⟨⊤, fun htop ↦ hne_bot (eq_bot_iff.mpr fun x hx ↦ htop ▸
      Hyperideal.mem_mul_iff.mpr ⟨[(x, 1)], List.cons_ne_nil _ _, fun p hp ↦ by
        rcases List.mem_singleton.mp hp with rfl; exact ⟨hx, trivial⟩, by simp⟩)⟩
    let J₀ : Hyperideal R := WellFounded.min hArt Bad hne_bad
    have hJ₀ : J₀ ∈ Bad := WellFounded.min_mem hArt Bad hne_bad
    obtain ⟨x, hxJ₀, hx_ann⟩ :
        ∃ x ∈ J₀, idealPow (Hyperideal.nilradical R) k * Hyperideal.span {x} ≠ ⊥ := by
      by_contra! hall
      apply hJ₀
      refine eq_bot_iff.mpr fun z ⟨l, _, hl, hzl⟩ ↦ ?_
      refine (⊥ : Hyperideal R).haddList_subset (fun w hw ↦ ?_) hzl
      rcases List.mem_map.mp hw with ⟨p, hp, rfl⟩
      have hmem : p.1 * p.2 ∈ idealPow (Hyperideal.nilradical R) k * Hyperideal.span {p.2} :=
        Hyperideal.mem_mul_iff.mpr ⟨[p], List.cons_ne_nil _ _, fun q hq ↦ by
          rcases List.mem_singleton.mp hq with hqp; subst hqp
          exact ⟨(hl q hp).1, Hyperideal.subset_span (Set.mem_singleton _)⟩, by simp⟩
      rw [hall p.2 (hl p hp).2] at hmem
      exact hmem
    have hspan_eq : Hyperideal.span ({x} : Set R) = J₀ := by
      refine le_antisymm (Hyperideal.span_le.mpr (Set.singleton_subset_iff.mpr hxJ₀)) ?_
      by_contra hnot
      exact WellFounded.not_lt_min hArt Bad hx_ann
        (lt_of_le_of_ne (Hyperideal.span_le.mpr (Set.singleton_subset_iff.mpr hxJ₀))
          fun h ↦ hnot h.ge)
    have hmul_sub : idealPow (Hyperideal.nilradical R) k * Hyperideal.span {x} ≤ J₀ := by
      rw [hspan_eq]; exact Hyperideal.mul_le_inf.trans inf_le_right
    have hmul_eq : idealPow (Hyperideal.nilradical R) k * Hyperideal.span {x} = J₀ := by
      refine le_antisymm hmul_sub fun y hyJ₀ ↦ ?_
      by_contra hy_not
      have hlt : idealPow (Hyperideal.nilradical R) k * Hyperideal.span {x} < J₀ :=
        lt_of_le_of_ne hmul_sub fun heq ↦ hy_not (heq.symm ▸ hyJ₀)
      have hpow_add : ∀ n : ℕ,
          idealPow (Hyperideal.nilradical R) (k + n) = idealPow (Hyperideal.nilradical R) k := by
        intro n
        induction n with
        | zero => rfl
        | succ d ih =>
          calc
            idealPow (Hyperideal.nilradical R) (k + (d + 1))
                = idealPow (Hyperideal.nilradical R) (k + d) * Hyperideal.nilradical R :=
                  idealPow_succ' _ _
            _ = idealPow (Hyperideal.nilradical R) k * Hyperideal.nilradical R := by rw [ih]
            _ = idealPow (Hyperideal.nilradical R) (k + 1) := (idealPow_succ' _ _).symm
            _ = idealPow (Hyperideal.nilradical R) k := hnil_pow.symm
      have hpow_mul : ∀ m n : ℕ,
          idealPow (Hyperideal.nilradical R) m * idealPow (Hyperideal.nilradical R) n =
            idealPow (Hyperideal.nilradical R) (m + n) := by
        intro m n
        induction n with
        | zero =>
          rw [idealPow_zero, Nat.add_zero]
          refine le_antisymm (Hyperideal.mul_le_inf.trans inf_le_left) fun y hy ↦ ?_
          exact Hyperideal.mem_mul_iff.mpr
            ⟨[(y, 1)], List.cons_ne_nil _ _, fun p hp ↦ by
              rcases List.mem_singleton.mp hp with rfl; exact ⟨hy, trivial⟩, by simp⟩
        | succ d ih =>
          calc
            idealPow (Hyperideal.nilradical R) m * idealPow (Hyperideal.nilradical R) (d + 1)
                = idealPow (Hyperideal.nilradical R) m *
                    (idealPow (Hyperideal.nilradical R) d * Hyperideal.nilradical R) := by
                  rw [idealPow_succ']
            _ = (idealPow (Hyperideal.nilradical R) m * idealPow (Hyperideal.nilradical R) d) *
                  Hyperideal.nilradical R := (hyperideal_mul_assoc _ _ _).symm
            _ = idealPow (Hyperideal.nilradical R) (m + d) * Hyperideal.nilradical R := by rw [ih]
            _ = idealPow (Hyperideal.nilradical R) (m + (d + 1)) := (idealPow_succ' _ _).symm
      have hpow2 : idealPow (Hyperideal.nilradical R) k * idealPow (Hyperideal.nilradical R) k =
          idealPow (Hyperideal.nilradical R) k :=
        (hpow_mul k k).trans (hpow_add k)
      have hmul_eq_self :
          idealPow (Hyperideal.nilradical R) k *
            (idealPow (Hyperideal.nilradical R) k * Hyperideal.span {x}) =
          idealPow (Hyperideal.nilradical R) k * Hyperideal.span {x} := by
        rw [← hyperideal_mul_assoc, hpow2]
      have hbad2 : idealPow (Hyperideal.nilradical R) k *
          (idealPow (Hyperideal.nilradical R) k * Hyperideal.span {x}) ∈ Bad := by
        refine Set.mem_ofPred.mpr ?_
        rw [hmul_eq_self, hmul_eq_self]
        exact hx_ann
      have hlt2 : idealPow (Hyperideal.nilradical R) k *
          (idealPow (Hyperideal.nilradical R) k * Hyperideal.span {x}) < J₀ := by
        rw [hmul_eq_self]
        exact hlt
      exact WellFounded.not_lt_min hArt Bad hbad2 hlt2
    have hx_in_mul : x ∈ idealPow (Hyperideal.nilradical R) k * Hyperideal.span {x} :=
      hmul_eq.symm ▸ hxJ₀
    obtain ⟨u, hu_pow, hxu⟩ := mul_span_singleton_subset_range_mul _ x hx_in_mul
    have hu_nil : u ∈ Hyperideal.nilradical R := by
      cases k with
      | zero =>
        rw [idealPow_zero, idealPow_succ, idealPow_zero] at hnil_pow
        have h1_mem : (1 : R) ∈ Hyperideal.nilradical R * ⊤ := hnil_pow ▸ trivial
        have h1_nil : (1 : R) ∈ Hyperideal.nilradical R :=
          ((Hyperideal.mul_le_inf : Hyperideal.nilradical R * ⊤ ≤
            Hyperideal.nilradical R ⊓ ⊤) h1_mem).1
        rw [Hyperideal.eq_top_iff_one_mem.mpr h1_nil]
        trivial
      | succ m =>
        rw [idealPow_succ] at hu_pow
        exact ((Hyperideal.mul_le_inf :
          Hyperideal.nilradical R * idealPow (Hyperideal.nilradical R) m ≤
            Hyperideal.nilradical R ⊓ idealPow (Hyperideal.nilradical R) m) hu_pow).1
    rcases Hyperideal.mem_nilradical_iff.mp hu_nil with ⟨m, hum⟩
    have hx_zero : x = 0 := by
      have hiter : ∀ n : ℕ, x = u ^ n * x := by
        intro n
        induction n with
        | zero => simp
        | succ d ih =>
          calc
            x = u * x := hxu
            _ = u * (u ^ d * x) := by rw [← ih]
            _ = u ^ (d + 1) * x := by rw [pow_succ']; ac_rfl
      rw [hiter m, hum, zero_mul]
    apply hx_ann
    have hspan0 : Hyperideal.span ({(0 : R)} : Set R) = ⊥ :=
      eq_bot_iff.mpr (Hyperideal.span_le.mpr
        (Set.singleton_subset_iff.mpr (⊥ : Hyperideal R).zero_mem))
    rw [hx_zero, hspan0]
    exact eq_bot_iff.mpr (Hyperideal.mul_le_inf.trans inf_le_right)
  have hprod_le_nil :
      idealListProd (sMax.toList.map KrasnerMaxSpectrum.asHyperideal) ≤
        Hyperideal.nilradical R := by
    rw [hnil_eq]
    refine le_iInf fun M ↦ le_iInf fun hMs ↦ ?_
    have hmem_list : M ∈ sMax.toList := Finset.mem_toList.mpr hMs
    clear hMs hnil_eq hnil_pow hnil_nilp hk
    generalize sMax.toList = lMax at hmem_list ⊢
    induction lMax with
    | nil => cases hmem_list
    | cons a l ih =>
      rw [List.map_cons, idealListProd]
      rw [List.mem_cons] at hmem_list
      rcases hmem_list with rfl | hmem_l
      · exact Hyperideal.mul_le_inf.trans inf_le_left
      · exact Hyperideal.mul_le_inf.trans (inf_le_right.trans (ih hmem_l))
  let L_list : List (Hyperideal R) :=
    replicateAppend k (sMax.toList.map KrasnerMaxSpectrum.asHyperideal)
  have hL_prod : idealListProd L_list = ⊥ := by
    refine eq_bot_iff.mpr (le_trans ?_ hnil_nilp.le)
    change idealListProd (replicateAppend k (sMax.toList.map KrasnerMaxSpectrum.asHyperideal)) ≤
      idealPow (Hyperideal.nilradical R) k
    clear hnil_eq hnil_pow hnil_nilp hk
    induction k with
    | zero => simp [replicateAppend, idealListProd, idealPow_zero]
    | succ m ih =>
      rw [replicateAppend, idealListProd_append, idealPow_succ]
      exact hyperideal_mul_mono hprod_le_nil ih
  have hwf_top : ∀ l : List (Hyperideal R),
      (∀ I ∈ l, I.IsMaximal) → WellFoundedGT (Set.Icc (idealListProd l) ⊤) := by
    intro l hl_max
    induction l with
    | nil =>
      rw [idealListProd]
      exact WellFounded.intro fun (L : Set.Icc (⊤ : Hyperideal R) ⊤) ↦
        ⟨L, fun (L' : Set.Icc (⊤ : Hyperideal R) ⊤) hlt ↦ by
          have hle : L'.1 ≤ L.1 := le_trans L'.2.2 L.2.1
          exact False.elim (not_le_of_gt (Subtype.coe_lt_coe.mpr hlt) hle)⟩
    | cons M tl ih =>
      rw [idealListProd]
      have hM_max : M.IsMaximal := hl_max M List.mem_cons_self
      have hle : M * idealListProd tl ≤ idealListProd tl := Hyperideal.mul_le_inf.trans inf_le_right
      have hwf_step : WellFoundedGT (Set.Icc (M * idealListProd tl) (idealListProd tl)) :=
        wellFoundedGT_Icc_of_isArtinian_of_annihilated hArt hM_max hle le_rfl
      exact wellFoundedGT_Icc_of_split hle le_top hwf_step
        (ih fun I hI ↦ hl_max I (List.mem_cons_of_mem M hI))
  have hL_max : ∀ I ∈ L_list, I.IsMaximal := by
    intro I hI
    have hmem_base : I ∈ sMax.toList.map KrasnerMaxSpectrum.asHyperideal := by
      dsimp only [L_list] at hI
      clear hL_prod hprod_le_nil hnil_eq hnil_pow hnil_nilp hk
      induction k with
      | zero => simp [replicateAppend] at hI
      | succ m ih =>
        rw [replicateAppend, List.mem_append] at hI
        exact hI.elim id ih
    rcases List.mem_map.mp hmem_base with ⟨M, _, rfl⟩
    exact M.isMaximal
  have hwf_all := hwf_top L_list hL_max
  rw [hL_prod] at hwf_all
  refine WellFounded.intro fun I ↦ ?_
  have hacc := hwf_all.apply ⟨I, bot_le, le_top⟩
  generalize hX : (⟨I, bot_le, le_top⟩ : Set.Icc (⊥ : Hyperideal R) ⊤) = X at hacc
  revert I
  induction hacc with
  | intro X _ ih =>
    intro I hX
    subst hX
    refine ⟨I, fun L hlt ↦ ih ⟨L, bot_le, le_top⟩ hlt L rfl⟩

/-- Remark `\ref{iii-26}`: If `R` is an Artinian commutative Krasner hyperring, then every prime
hyperideal of `R` is maximal and `mSpec(R)` is finite; moreover, `R` is Artinian if and only if
`R` is Noetherian and `dim(R) ≤ 0`. -/
theorem rem3_26_artinian_properties :
    (Hyperideal.IsArtinian R →
      (∀ P : Hyperideal R, P.IsPrime → P.IsMaximal) ∧ Finite (mSpec R)) ∧
      (Hyperideal.IsArtinian R ↔ Hyperideal.IsNoetherian R ∧ KrasnerSpectrum.krullDim R ≤ 0) := by
  refine ⟨fun hArt ↦ ⟨fun P hP ↦ isMaximal_of_isArtinian_isPrime hArt hP,
      finite_mSpec_of_isArtinian hArt⟩, ⟨fun hArt ↦ ⟨isNoetherian_of_isArtinian hArt, ?_⟩,
      fun ⟨hNoeth, hdim⟩ ↦ isArtinian_of_isNoetherian_of_krullDim_le_zero hNoeth hdim⟩⟩
  refine Order.krullDim_nonpos_iff_forall_isMax.mpr fun x y hxy ↦ ?_
  have hmax := isMaximal_of_isArtinian_isPrime hArt x.isPrime
  have hxy_eq : x.asHyperideal = y.asHyperideal := le_antisymm hxy fun a ha ↦ by
    by_contra ha_not
    have hgt : x.asHyperideal < y.asHyperideal := lt_of_le_of_ne hxy fun heq ↦ ha_not (heq ▸ ha)
    exact y.isPrime.1 (hmax.2 y.asHyperideal hgt)
  exact (KrasnerSpectrum.ext hxy_eq).ge

/-- Section 3 (line 645) & Proposition `\ref{iii-28}`: If `R` is a Noetherian commutative Krasner
hyperring, then `Spec(R)` is a Noetherian topological space, and the following are equivalent:
(i) `R` is Artinian;
(ii) `Spec(R)` is discrete and finite;
(iii) `Spec(R)` is discrete. -/
theorem prop3_28_noetherian_artinian_tfae (hNoeth : Hyperideal.IsNoetherian R) :
    TopologicalSpace.NoetherianSpace (Spec R) ∧
      List.TFAE [
        Hyperideal.IsArtinian R,
        DiscreteTopology (Spec R) ∧ Finite (Spec R),
        DiscreteTopology (Spec R)
      ] := by
  refine ⟨KrasnerSpectrum.noetherianSpace_of_isNoetherian hNoeth, ?_⟩
  tfae_have 1 → 2 := fun hArt ↦ by
    have hdim : KrasnerSpectrum.krullDim R ≤ 0 :=
      ((rem3_26_artinian_properties (R := R)).2.mp hArt).2
    have ht1 : T1Space (Spec R) := KrasnerSpectrum.t1Space_iff_krullDim_le_zero.mpr hdim
    have hsurj : Function.Surjective (KrasnerMaxSpectrum.toKrasnerSpectrum (R := R)) := by
      rw [← Set.range_eq_univ]
      exact KrasnerSpectrum.t1Space_iff_range_toKrasnerSpectrum_eq_univ.mp ht1
    have hfin_spec : Finite (Spec R) := @Finite.of_surjective _ _
      (finite_mSpec_of_isArtinian hArt) _ hsurj
    refine ⟨discreteTopology_iff_isOpen_singleton.mpr fun x ↦ ?_, hfin_spec⟩
    exact isClosed_compl_iff.mp (Set.Finite.isClosed
      (@Set.toFinite (Spec R) ({x}ᶜ) (@Subtype.finite (Spec R) hfin_spec _)))
  tfae_have 2 → 3 := And.left
  tfae_have 3 → 1 := fun hdisc ↦ by
    have ht1 : T1Space (Spec R) := @T1Space.mk (Spec R) _ fun x ↦ @isClosed_discrete _ _ hdisc {x}
    have hdim : KrasnerSpectrum.krullDim R ≤ 0 :=
      KrasnerSpectrum.t1Space_iff_krullDim_le_zero.mp ht1
    exact isArtinian_of_isNoetherian_of_krullDim_le_zero hNoeth hdim
  tfae_finish

/-- Proposition `\ref{iii-29}`: The irreducible components of `Spec(R)` are precisely the closed
sets `V(P)` where `P` is a minimal prime hyperideal of `R`. -/
theorem prop3_29_irreducibleComponents :
    irreducibleComponents (Spec R) =
      {Z : Set (Spec R) | ∃ P : Spec R, Minimal (fun _ : Spec R ↦ True) P ∧
        Z = def3_3_V (P.asHyperideal : Set R)} := by
  ext Z
  simp only [irreducibleComponents, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hZ_irr, hZ_max⟩
    have hZ_cl : IsClosed Z :=
      isClosed_of_mem_irreducibleComponents Z ⟨hZ_irr, hZ_max⟩
    rcases (KrasnerSpectrum.isClosed_iff_zeroLocus_hyperideal Z).mp hZ_cl with ⟨I, rfl⟩
    have hrad_prime : I.radical.IsPrime :=
      (KrasnerSpectrum.isIrreducible_zeroLocus_iff I).mp hZ_irr
    let P : Spec R := ⟨I.radical, hrad_prime⟩
    have hVP : KrasnerSpectrum.zeroLocus (I : Set R) = def3_3_V (P.asHyperideal : Set R) :=
      (KrasnerSpectrum.zeroLocus_radical I).symm
    refine ⟨P, ⟨trivial, fun Q _ hQP ↦ ?_⟩, hVP⟩
    have hVQ_irr : IsIrreducible (KrasnerSpectrum.zeroLocus (Q.asHyperideal : Set R)) :=
      (KrasnerSpectrum.isIrreducible_zeroLocus_iff Q.asHyperideal).mpr
        (by rw [Q.isPrime.radical]; exact Q.isPrime)
    have hsub : KrasnerSpectrum.zeroLocus (I : Set R) ⊆
        KrasnerSpectrum.zeroLocus (Q.asHyperideal : Set R) := by
      rw [hVP]
      exact KrasnerSpectrum.zeroLocus_anti hQP
    have heq_V := hZ_max hVQ_irr hsub
    rw [hVP] at heq_V
    have hle_rad := KrasnerSpectrum.zeroLocus_subset_zeroLocus_iff.mp heq_V
    rwa [Q.isPrime.radical, P.isPrime.radical] at hle_rad
  · rintro ⟨P, ⟨_, hP_min⟩, rfl⟩
    refine ⟨(KrasnerSpectrum.isIrreducible_zeroLocus_iff P.asHyperideal).mpr
      (by rw [P.isPrime.radical]; exact P.isPrime), fun U hU hVU ↦ ?_⟩
    have hcl_irr : IsIrreducible (closure U) := hU.closure
    rcases (KrasnerSpectrum.isClosed_iff_zeroLocus_hyperideal (closure U)).mp isClosed_closure with
      ⟨J, hJ⟩
    rw [hJ] at hcl_irr
    have hJ_prime : J.radical.IsPrime :=
      (KrasnerSpectrum.isIrreducible_zeroLocus_iff J).mp hcl_irr
    let Q : Spec R := ⟨J.radical, hJ_prime⟩
    have hsub_cl : def3_3_V (P.asHyperideal : Set R) ⊆
        KrasnerSpectrum.zeroLocus (J : Set R) :=
      hVU.trans (hJ ▸ subset_closure)
    have hQP : Q ≤ P := by
      have hle := KrasnerSpectrum.zeroLocus_subset_zeroLocus_iff.mp hsub_cl
      rwa [P.isPrime.radical] at hle
    have hPQ : P ≤ Q := hP_min trivial hQP
    have heq_cl : closure U = def3_3_V (P.asHyperideal : Set R) := by
      rw [hJ, ← KrasnerSpectrum.zeroLocus_radical J]
      exact congrArg (fun I : Hyperideal R ↦ KrasnerSpectrum.zeroLocus (I : Set R))
        (le_antisymm hQP hPQ)
    exact subset_closure.trans heq_cl.le

/-- Theorem `\ref{iii-30}`: If `R` is a local commutative Krasner hyperring, then `R` has no
nontrivial idempotents and `Spec(R)` is connected. -/
theorem thm3_30_local_connected (hloc : Hyperideal.IsLocal R) :
    (∀ e : R, ¬ IsNontrivialIdempotent e) ∧ ConnectedSpace (Spec R) := by
  rcases hloc with ⟨M, hM, hM_uniq⟩
  have hnt : Nontrivial R := ⟨⟨0, 1, fun h01 ↦ hM.1
    (Hyperideal.eq_top_iff_one_mem.mpr (h01 ▸ M.zero_mem))⟩⟩
  have hno_idem : ∀ e : R, ¬ IsNontrivialIdempotent e := by
    rintro e ⟨hee, he0, he1⟩
    have he_not_unit : ¬ IsUnit e := by
      rintro ⟨u, rfl⟩
      have h1 : (u : R) = 1 := calc
        (u : R) = (u : R) * ((u : R) * (u⁻¹ : Rˣ)) := by rw [Units.mul_inv, mul_one]
        _ = ((u : R) * (u : R)) * (u⁻¹ : Rˣ) := (mul_assoc _ _ _).symm
        _ = (u : R) * (u⁻¹ : Rˣ) := by rw [hee]
        _ = 1 := Units.mul_inv u
      exact he1 h1
    have heM : e ∈ M := by
      have hspan_ne_top : Hyperideal.span ({e} : Set R) ≠ ⊤ := fun htop ↦ by
        have h1_in : (1 : R) ∈ Hyperideal.span ({e} : Set R) := by rw [htop]; trivial
        obtain ⟨r, hr⟩ := Hyperideal.mem_span_singleton.mp h1_in
        exact he_not_unit ⟨⟨e, r, mul_comm r e ▸ hr, hr⟩, rfl⟩
      obtain ⟨N, hN, heN⟩ := Hyperideal.exists_le_isMaximal hspan_ne_top
      rw [← hM_uniq N hN]
      exact heN (Hyperideal.subset_span (Set.mem_singleton e))
    have h0 : (0 : R) ∈ (e * ·) '' HyperAdd.hadd 1 (-e) := by
      rw [NonUnitalKrasnerHyperring.mul_hadd, mul_one, mul_neg, hee]
      exact Polygroup.zero_mem_hadd_neg e
    rcases h0 with ⟨f, hf, hef⟩
    dsimp only at hef
    have hf_not_unit : ¬ IsUnit f := by
      rintro ⟨u, rfl⟩
      have he0' : e = 0 := calc
        e = e * ((u : R) * (u⁻¹ : Rˣ)) := by rw [Units.mul_inv, mul_one]
        _ = (e * (u : R)) * (u⁻¹ : Rˣ) := (mul_assoc _ _ _).symm
        _ = 0 := by rw [hef, zero_mul]
      exact he0 he0'
    have hfM : f ∈ M := by
      have hspan_ne_top : Hyperideal.span ({f} : Set R) ≠ ⊤ := fun htop ↦ by
        have h1_in : (1 : R) ∈ Hyperideal.span ({f} : Set R) := by rw [htop]; trivial
        obtain ⟨r, hr⟩ := Hyperideal.mem_span_singleton.mp h1_in
        exact hf_not_unit ⟨⟨f, r, mul_comm r f ▸ hr, hr⟩, rfl⟩
      obtain ⟨N, hN, hfN⟩ := Hyperideal.exists_le_isMaximal hspan_ne_top
      rw [← hM_uniq N hN]
      exact hfN (Hyperideal.subset_span (Set.mem_singleton f))
    have h1_mem : (1 : R) ∈ HyperAdd.hadd e f := by
      rw [AddCanonicalHypergroup.hadd_comm]
      simpa only [neg_neg] using (Polygroup.mem_hadd_rev hf).1
    exact hM.1 (Hyperideal.eq_top_iff_one_mem.mpr (M.hadd_subset heM hfM h1_mem))
  refine ⟨hno_idem, ?_⟩
  by_contra hdisc
  obtain ⟨I, J, hco, _, hI_top, hJ_top, _⟩ := @thm3_16_disconnected_decomp R _ hnt hdisc
  obtain ⟨M₁, hM₁, hIM₁⟩ := Hyperideal.exists_le_isMaximal hI_top
  obtain ⟨M₂, hM₂, hJM₂⟩ := Hyperideal.exists_le_isMaximal hJ_top
  rw [hM_uniq M₁ hM₁] at hIM₁
  rw [hM_uniq M₂ hM₂] at hJM₂
  have htop_le : I ⊔ J ≤ M := sup_le hIM₁ hJM₂
  rw [hco] at htop_le
  exact hM.1 (top_unique htop_le)

end ArtinianNoetherianAndComponents

end Papers.arxiv_2502_15748
