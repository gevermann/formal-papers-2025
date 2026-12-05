module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Dow, Hayden Pecoraro, "New examples in
   the study of selectively separable spaces", arXiv:2509.22590,
   https://arxiv.org/abs/2509.22590. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_22590.MainLemma

open Filter Topology Cardinal

namespace Papers.arxiv_2509_22590

public section

/-! ### Regularity of the bounding number $\mathfrak{b}$ -/

/-- The bounding number $\mathfrak{b}$ is a regular cardinal. -/
theorem isRegular_boundingNumber : Cardinal.boundingNumber.IsRegular := by
  classical
  refine ⟨Cardinal.aleph0_lt_boundingNumber.le, ?_⟩
  by_contra! hcof
  let Ω := Set.Iio Cardinal.boundingNumber.ord
  have hcof_eq : Order.cof Ω = Cardinal.lift.{1, 0} Cardinal.boundingNumber.ord.cof := by
    rw [Ordinal.cof_Iio, Ordinal.lift_cof]
  obtain ⟨S, hS_cof, hS_card⟩ := Order.exists_cof_eq (α := Ω)
  have hS_lt : #S < Cardinal.lift.{1, 0} Cardinal.boundingNumber := by
    rw [hS_card, hcof_eq]
    exact Cardinal.lift_lt.mpr hcof
  have hblock : ∀ i : S, ∃ g : ℕ → ℕ,
      ∀ α : {α : Ordinal.{0} // α < Cardinal.boundingNumber.ord},
        α.1 ≤ i.1.1 → unboundedFam α ≤ᶠ[atTop] g := by
    intro i
    let SubIdx := {α : {α : Ordinal.{0} // α < Cardinal.boundingNumber.ord} // α.1 ≤ i.1.1}
    have hSub_lt : #SubIdx < Cardinal.lift.{1, 0} Cardinal.boundingNumber := by
      have hle : #SubIdx ≤ #(Set.Iio (i.1.1 + 1)) := by
        refine Cardinal.mk_le_of_injective
          (f := fun x : SubIdx ↦
            (⟨x.1.1, Order.lt_add_one_iff.mpr x.2⟩ : Set.Iio (i.1.1 + 1))) ?_
        intro a b h
        exact Subtype.ext (Subtype.ext (Subtype.mk.inj h))
      have hcard_iio : #(Set.Iio (i.1.1 + 1)) = Cardinal.lift.{1, 0} (i.1.1 + 1).card := by
        simp
      have hlim : Order.IsSuccLimit Cardinal.boundingNumber.ord :=
        Cardinal.isSuccLimit_ord Cardinal.aleph0_lt_boundingNumber.le
      have hlt_ord : i.1.1 + 1 < Cardinal.boundingNumber.ord := hlim.add_one_lt i.1.2
      have hlt_card : (i.1.1 + 1).card < Cardinal.boundingNumber := Cardinal.lt_ord.mp hlt_ord
      rw [hcard_iio] at hle
      exact hle.trans_lt (Cardinal.lift_lt.mpr hlt_card)
    obtain ⟨g, hg⟩ := Cardinal.exists_eventually_le_of_mk_lt_boundingNumber
      (fun x : SubIdx ↦ unboundedFam x.1) hSub_lt
    exact ⟨g, fun α hα ↦ hg ⟨α, hα⟩⟩
  choose g_block hg_block using hblock
  obtain ⟨g, hg⟩ := Cardinal.exists_eventually_le_of_mk_lt_boundingNumber g_block hS_lt
  obtain ⟨α, hfreq⟩ := not_isEventuallyBounded_unboundedFam g
  obtain ⟨i, hiS, hαi⟩ := hS_cof ⟨α.1, α.2⟩
  have hcomb : ∀ᶠ n in atTop, unboundedFam α n ≤ g n :=
    (hg_block ⟨i, hiS⟩ α hαi).mp ((hg ⟨i, hiS⟩).mono fun _ h2 h1 ↦ h1.trans h2)
  obtain ⟨n, hn_lt, hn_le⟩ := (hfreq.and_eventually hcomb).exists
  exact not_lt_of_ge hn_le hn_lt

/-! ### Convergence in $\tau_0$ and sequential closure -/

private lemma infinite_Q_part_inter_basicNbhd (q : ℚ) (t : List Bool) (n : ℕ) :
    (Q_part t ∩ basicNbhd q n).Infinite := by
  intro hfin
  let N : ℕ := hfin.toFinset.card + 2
  have hex : ∀ m : Fin N, ∃ y : ℚ, y ∈ Q_part t ∩ annulus q (n + m.1) := by
    intro m
    have hann_ne : (annulus q (n + m.1)).Nonempty := by
      obtain ⟨y, hy1, hy2⟩ :=
        Set.exists_of_ssubset (basicNbhd_strictAnti q (Nat.lt_succ_self (n + m.1)))
      exact ⟨y, mem_annulus_iff.mpr ⟨hy1, hy2⟩⟩
    have hann_open : @IsOpen ℚ (basisTopology tau0) (annulus q (n + m.1)) := by
      have heq : annulus q (n + m.1) = basicNbhd q (n + m.1) \ basicNbhd q (n + m.1 + 1) := by
        ext x; simp [mem_annulus_iff]
      rw [heq]
      let _ : TopologicalSpace ℚ := basisTopology tau0
      exact (isClopenBasis_tau0.isOpen (basicNbhd_mem_tau0 q (n + m.1))).sdiff
        (isClopenBasis_tau0.isClopen (basicNbhd_mem_tau0 q (n + m.1 + 1))).1
    let _ : TopologicalSpace ℚ := basisTopology tau0
    obtain ⟨y, hy_ann, hyQ⟩ :=
      (dense_Q_part t).inter_open_nonempty (annulus q (n + m.1)) hann_open hann_ne
    exact ⟨y, hyQ, hy_ann⟩
  choose y hy using hex
  have hy_inj : Function.Injective y := by
    intro a b hab
    have ha := mem_annulus_iff.mp (hy a).2
    have hb := mem_annulus_iff.mp (hy b).2
    have hb1 : y a ∈ basicNbhd q (n + b.1) := hab ▸ hb.1
    have hb2 : y a ∉ basicNbhd q (n + b.1 + 1) := hab ▸ hb.2
    have hle1 : n + a.1 ≤ n + b.1 := by
      by_contra! hlt
      have hsucc : n + b.1 + 1 ≤ n + a.1 := by omega
      exact hb2 (basicNbhd_anti q hsucc ha.1)
    have hle2 : n + b.1 ≤ n + a.1 := by
      by_contra! hlt
      have hsucc : n + a.1 + 1 ≤ n + b.1 := by omega
      exact ha.2 (basicNbhd_anti q hsucc hb1)
    exact Fin.ext (by omega)
  have hsub : ∀ m : Fin N, y m ∈ hfin.toFinset := fun m ↦
    hfin.mem_toFinset.mpr
      ⟨(hy m).1, basicNbhd_anti q (Nat.le_add_right n m.1) (mem_annulus_iff.mp (hy m).2).1⟩
  have hsub_fin : Finset.univ.image y ⊆ hfin.toFinset :=
    Finset.image_subset_iff.mpr fun m _ ↦ hsub m
  have hcard := Finset.card_le_card hsub_fin
  rw [Finset.card_image_of_injective _ hy_inj, Finset.card_fin] at hcard
  omega

/-- For every $q \in \mathbb{Q}$ and $t \in 2^{<\omega}$, there exists a sequence
$I \subseteq Q_t$ converging to $q$ in $\tau_0$. -/
theorem exists_seqConvergesIn_Q_part (q : ℚ) (t : List Bool) :
    ∃ I : Set ℚ, I ⊆ Q_part t ∧ SeqConvergesIn tau0 I q := by
  classical
  have hstep : ∀ (n : ℕ) (prev : ∀ m < n, ℚ),
      ∃ y : ℚ, y ∈ (Q_part t ∩ basicNbhd q n) \
        ({q} ∪ (Finset.univ.image (fun m : Fin n ↦ prev m.1 m.2) : Set ℚ)) := fun n prev ↦
    ((infinite_Q_part_inter_basicNbhd q t n).sdiff
      ((Set.finite_singleton q).union (Finset.finite_toSet _))).nonempty
  let x : ℕ → ℚ := WellFounded.fix Nat.lt_wfRel.wf fun n prev ↦ Classical.choose (hstep n prev)
  have hx_eq : ∀ n : ℕ, x n = Classical.choose (hstep n fun m _ ↦ x m) := fun n ↦
    WellFounded.fix_eq Nat.lt_wfRel.wf _ n
  have hx_spec : ∀ n : ℕ, x n ∈ (Q_part t ∩ basicNbhd q n) \
      ({q} ∪ (Finset.univ.image (fun m : Fin n ↦ x m.1) : Set ℚ)) := fun n ↦ by
    rw [hx_eq n]
    exact Classical.choose_spec (hstep n fun m _ ↦ x m)
  have hx_inj : Function.Injective x := by
    suffices hlt : ∀ m n : ℕ, m < n → x m ≠ x n by
      intro m n hmn
      rcases lt_trichotomy m n with h1 | rfl | h2
      · exact (hlt m n h1 hmn).elim
      · rfl
      · exact (hlt n m h2 hmn.symm).elim
    intro m n hmn h_eq
    apply (hx_spec n).2
    refine Or.inr (Finset.mem_coe.mpr (Finset.mem_image.mpr ?_))
    exact ⟨⟨m, hmn⟩, Finset.mem_univ _, h_eq⟩
  refine ⟨Set.range x, ?_, seqConvergesIn_iff.mpr ⟨Set.infinite_range_of_injective hx_inj, ?_⟩⟩
  · rintro _ ⟨n, rfl⟩
    exact (hx_spec n).1.1
  · intro W hW hqW
    have hW_open : @IsOpen ℚ (inferInstance : TopologicalSpace ℚ) W := by
      rw [← generateFrom_tau0_eq]
      exact isClopenBasis_tau0.isOpen hW
    rw [Metric.isOpen_iff] at hW_open
    obtain ⟨ε, hε, hball⟩ := hW_open q hqW
    obtain ⟨N, hN⟩ := exists_nat_gt (Real.sqrt 2 / (2 * ε))
    have hnbhd_sub : basicNbhd q N ⊆ W := by
      intro y hy
      apply hball
      rw [Metric.mem_ball, Rat.dist_eq, abs_sub_lt_iff]
      rw [mem_basicNbhd_iff] at hy
      have hr_lt : baseRadius N < ε := by
        rw [baseRadius_def, div_lt_iff₀ (by positivity)]
        have hpos1 : 0 < 2 * ε := by positivity
        rw [div_lt_iff₀ hpos1] at hN
        nlinarith [Real.sqrt_pos.mpr zero_lt_two]
      constructor <;> linarith [hy.1, hy.2]
    have hsub : Set.range x \ W ⊆ x '' (Finset.range N : Set ℕ) := by
      rintro _ ⟨⟨n, rfl⟩, hxW⟩
      by_cases hnN : n < N
      · exact ⟨n, Finset.mem_coe.mpr (Finset.mem_range.mpr hnN), rfl⟩
      · exfalso
        exact hxW (hnbhd_sub (basicNbhd_anti q (Nat.not_lt.mp hnN) (hx_spec n).1.2))
    exact ((Finset.finite_toSet (Finset.range N)).image x).subset hsub

/-- If $I \subseteq A$ converges to $q$ in $\tau$, then $q$ lies in the $\tau$-sequential
closure of $A$. -/
theorem seqConvergesIn_imp_mem_seqClosure {τ : Set (Set ℚ)} (hτ : IsClopenBasis τ)
    {I A : Set ℚ} {q : ℚ} (hconv : SeqConvergesIn τ I q) (hIA : I ⊆ A) :
    q ∈ @seqClosure ℚ (basisTopology τ) A := by
  let _ : TopologicalSpace ℚ := basisTopology τ
  have hconv' := seqConvergesIn_iff.mp hconv
  let _ : Infinite I := Set.infinite_coe_iff.mpr hconv'.1
  let _ : Encodable I := Encodable.ofCountable I
  let e : ℕ ≃ I := (Denumerable.ofEncodableOfInfinite I).eqv.symm
  let u : ℕ → ℚ := fun n ↦ (e n).1
  have hu_inj : Function.Injective u := Subtype.val_injective.comp e.injective
  refine ⟨u, fun n ↦ hIA (e n).2, ?_⟩
  rw [(TopologicalSpace.IsTopologicalBasis.nhds_hasBasis hτ.isTopologicalBasis).tendsto_right_iff]
  intro W ⟨hWτ, hqW⟩
  have hfin : {n : ℕ | u n ∉ W}.Finite := by
    refine ((hconv'.2 W hWτ hqW).preimage hu_inj.injOn).subset ?_
    intro n hn
    exact ⟨(e n).2, hn⟩
  have hcof : ∀ᶠ n in cofinite, u n ∈ W := by
    rw [Filter.eventually_cofinite]
    simpa using hfin
  rw [← Nat.cofinite_eq_atTop]
  exact hcof

/-! ### Prefix chains, prefix anti-chains, and branch avoidance -/

/-- A subset $T \subseteq 2^{<\omega}$ is a prefix chain if any two elements are comparable
under prefix order. -/
def IsPrefixChain (T : Set (List Bool)) : Prop :=
  ∀ s₁ ∈ T, ∀ s₂ ∈ T, s₁ <+: s₂ ∨ s₂ <+: s₁

@[simp]
theorem isPrefixChain_iff {T : Set (List Bool)} :
    IsPrefixChain T ↔ ∀ s₁ ∈ T, ∀ s₂ ∈ T, s₁ <+: s₂ ∨ s₂ <+: s₁ :=
  Iff.rfl

/-- A subset $T \subseteq 2^{<\omega}$ is a prefix anti-chain if distinct elements are
incomparable under prefix order. -/
def IsPrefixAntiChain (T : Set (List Bool)) : Prop :=
  ∀ s₁ ∈ T, ∀ s₂ ∈ T, s₁ ≠ s₂ → ¬ s₁ <+: s₂

@[simp]
theorem isPrefixAntiChain_iff {T : Set (List Bool)} :
    IsPrefixAntiChain T ↔ ∀ s₁ ∈ T, ∀ s₂ ∈ T, s₁ ≠ s₂ → ¬ s₁ <+: s₂ :=
  Iff.rfl

private def branchPrefix (ρ : ℕ → Bool) (n : ℕ) : List Bool :=
  List.ofFn (fun i : Fin n ↦ ρ i)

private lemma branchPrefix_length (ρ : ℕ → Bool) (n : ℕ) :
    (branchPrefix ρ n).length = n := by
  simp [branchPrefix]

private lemma branchPrefix_isPrefix_of_le (ρ : ℕ → Bool) {m n : ℕ} (hmn : m ≤ n) :
    branchPrefix ρ m <+: branchPrefix ρ n := by
  rw [List.prefix_iff_getElem]
  refine ⟨by simp [branchPrefix, hmn], fun i hi ↦ ?_⟩
  simp [branchPrefix]

/-- Every infinite subset $T \subseteq 2^{<\omega}$ contains an infinite subset $T' \subseteq T$
that is either a prefix chain or a prefix anti-chain. -/
theorem exists_infinite_chain_or_antichain {T : Set (List Bool)} (hT : T.Infinite) :
    ∃ T' : Set (List Bool), T' ⊆ T ∧ T'.Infinite ∧ (IsPrefixChain T' ∨ IsPrefixAntiChain T') := by
  classical
  let Desc : List Bool → Set (List Bool) := fun s ↦ {t ∈ T | s <+: t}
  have hDesc_nil : (Desc []).Infinite := by
    convert hT using 1
    ext t; simp [Desc]
  have hDesc_split : ∀ s : List Bool,
      Desc s ⊆ {s} ∪ Desc (s ++ [true]) ∪ Desc (s ++ [false]) := by
    intro s t ⟨htT, hst⟩
    obtain ⟨rest, rfl⟩ := hst
    cases rest with
    | nil => exact Or.inl (Or.inl (by simp))
    | cons b tail =>
      cases b
      · exact Or.inr ⟨htT, ⟨tail, by simp⟩⟩
      · exact Or.inl (Or.inr ⟨htT, ⟨tail, by simp⟩⟩)
  let stepNode : List Bool → List Bool := fun s ↦
    if (Desc (s ++ [true])).Infinite then s ++ [true] else s ++ [false]
  let nodeSeq : ℕ → List Bool := Nat.rec [] fun _ s ↦ stepNode s
  have hnode_inv : ∀ n : ℕ, (nodeSeq n).length = n ∧ (Desc (nodeSeq n)).Infinite := by
    intro n
    induction n with
    | zero => exact ⟨rfl, hDesc_nil⟩
    | succ k ih =>
      change (stepNode (nodeSeq k)).length = k + 1 ∧ (Desc (stepNode (nodeSeq k))).Infinite
      dsimp only [stepNode]
      split_ifs with htrue
      · exact ⟨by simp [ih.1], htrue⟩
      · refine ⟨by simp [ih.1], ?_⟩
        by_contra hfalse
        have hfin : (Desc (nodeSeq k)).Finite :=
          (((Set.finite_singleton (nodeSeq k)).union (Set.not_infinite.mp htrue)).union
            (Set.not_infinite.mp hfalse)).subset (hDesc_split (nodeSeq k))
        exact ih.2 hfin
  have hnode_pref : ∀ m n : ℕ, m ≤ n → nodeSeq m <+: nodeSeq n := by
    intro m n hmn
    induction hmn with
    | refl => exact List.prefix_rfl
    | @step k _ ih =>
      refine ih.trans ?_
      change nodeSeq k <+: stepNode (nodeSeq k)
      dsimp only [stepNode]
      split_ifs <;> exact List.prefix_append _ _
  let ρ : ℕ → Bool := fun i ↦ (nodeSeq (i + 1))[i]'(by rw [(hnode_inv (i + 1)).1]; omega)
  have hnode_eq_bp : ∀ n : ℕ, nodeSeq n = branchPrefix ρ n := by
    intro n
    apply List.ext_getElem
    · rw [(hnode_inv n).1, branchPrefix_length]
    · intro i hi1 hi2
      have hpref := hnode_pref (i + 1) n (by rw [(hnode_inv n).1] at hi1; omega)
      have hget := List.IsPrefix.getElem hpref (i := i) (by rw [(hnode_inv (i + 1)).1]; omega)
      simpa [ρ, branchPrefix] using hget.symm
  let OnBranch : Set (List Bool) := {t ∈ T | t = branchPrefix ρ t.length}
  by_cases hon_inf : OnBranch.Infinite
  · refine ⟨OnBranch, fun _ h ↦ h.1, hon_inf, Or.inl ?_⟩
    intro s₁ hs₁ s₂ hs₂
    rw [hs₁.2, hs₂.2]
    rcases le_total s₁.length s₂.length with h12 | h21
    · exact Or.inl (branchPrefix_isPrefix_of_le ρ h12)
    · exact Or.inr (branchPrefix_isPrefix_of_le ρ h21)
  · have hon_fin : OnBranch.Finite := Set.not_infinite.mp hon_inf
    let N₀ : ℕ := (hon_fin.toFinset.image List.length).sup id + 1
    have hnot_on : ∀ t ∈ T, N₀ ≤ t.length → t ≠ branchPrefix ρ t.length := by
      intro t htT hlen heq
      have hle : t.length ≤ N₀ - 1 :=
        Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨t, hon_fin.mem_toFinset.mpr ⟨htT, heq⟩, rfl⟩)
      omega
    have hex_step : ∀ m : ℕ, N₀ ≤ m → ∃ t ∈ T, branchPrefix ρ m <+: t := by
      intro m _
      have hdesc_m : (Desc (branchPrefix ρ m)).Infinite := by
        rw [← hnode_eq_bp m]
        exact (hnode_inv m).2
      obtain ⟨t, htT, hpref⟩ := hdesc_m.nonempty
      exact ⟨t, htT, hpref⟩
    let t₀ : List Bool := Classical.choose (hex_step N₀ le_rfl)
    let stepPair : ℕ × List Bool → ℕ × List Bool := fun p ↦
      let m := max N₀ (p.2.length + 1)
      (m, Classical.choose (hex_step m (le_max_left _ _)))
    let pairRec : ℕ → ℕ × List Bool := Nat.rec (N₀, t₀) fun _ prev ↦ stepPair prev
    have hpair_inv : ∀ k : ℕ,
        N₀ ≤ (pairRec k).1 ∧ (pairRec k).2 ∈ T ∧
        branchPrefix ρ (pairRec k).1 <+: (pairRec k).2 ∧
        (pairRec k).1 ≤ (pairRec k).2.length := by
      intro k
      induction k with
      | zero =>
        have ht₀ := Classical.choose_spec (hex_step N₀ le_rfl)
        change N₀ ≤ N₀ ∧ t₀ ∈ T ∧ branchPrefix ρ N₀ <+: t₀ ∧ N₀ ≤ t₀.length
        refine ⟨le_rfl, ht₀.1, ht₀.2, ?_⟩
        have hlen := ht₀.2.length_le
        rw [branchPrefix_length] at hlen
        exact hlen
      | succ k _ =>
        change N₀ ≤ (stepPair (pairRec k)).1 ∧ (stepPair (pairRec k)).2 ∈ T ∧
          branchPrefix ρ (stepPair (pairRec k)).1 <+: (stepPair (pairRec k)).2 ∧
          (stepPair (pairRec k)).1 ≤ (stepPair (pairRec k)).2.length
        dsimp only [stepPair]
        have htk := Classical.choose_spec
          (hex_step (max N₀ ((pairRec k).2.length + 1)) (le_max_left _ _))
        refine ⟨le_max_left _ _, htk.1, htk.2, ?_⟩
        have hlen := htk.2.length_le
        rw [branchPrefix_length] at hlen
        exact hlen
    have hpair_step : ∀ k : ℕ, (pairRec k).2.length + 1 ≤ (pairRec (k + 1)).1 := fun k ↦
      le_max_right N₀ ((pairRec k).2.length + 1)
    have hpair_mono : StrictMono (fun k ↦ (pairRec k).2.length) := by
      refine strictMono_nat_of_lt_succ fun k ↦ ?_
      have h1 := hpair_step k
      have h2 := (hpair_inv (k + 1)).2.2.2
      omega
    have hanti : IsPrefixAntiChain (Set.range fun k : ℕ ↦ (pairRec k).2) := by
      rintro _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ hne hpref
      have hjk : j ≠ k := fun h ↦ hne (congr_arg (fun n ↦ (pairRec n).2) h)
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · have hlen_lt : (pairRec j).2.length < (pairRec k).1 := by
          have hk1 : j + 1 ≤ k := Nat.succ_le_of_lt hlt
          have h1 : (pairRec (j + 1)).1 ≤ (pairRec k).1 := by
            clear hne hpref hjk hlt
            induction hk1 with
            | refl => exact le_rfl
            | @step m _ ih =>
              exact ih.trans ((hpair_inv m).2.2.2.trans ((Nat.le_succ _).trans (hpair_step m)))
          exact Nat.lt_of_succ_le ((hpair_step j).trans h1)
        have hnot_bp : (pairRec j).2 ≠ branchPrefix ρ (pairRec j).2.length :=
          hnot_on (pairRec j).2 (hpair_inv j).2.1
            ((hpair_inv j).1.trans (hpair_inv j).2.2.2)
        have hex_diff : ∃ (i : ℕ) (hi : i < (pairRec j).2.length),
            (pairRec j).2[i] ≠ ρ i := by
          by_contra! hall
          apply hnot_bp
          apply List.ext_getElem
          · simp [branchPrefix]
          · intro i hi1 hi2
            simp [branchPrefix, hall i hi1]
        obtain ⟨i, hi_len, hi_ne⟩ := hex_diff
        have hpref_k := (hpair_inv k).2.2.1
        have hi_k : i < (pairRec k).1 := hi_len.trans hlen_lt
        have hget1 := List.IsPrefix.getElem hpref (i := i) hi_len
        have hget2 := List.IsPrefix.getElem hpref_k (i := i)
          (by simpa [branchPrefix_length] using hi_k)
        simp only [branchPrefix, List.getElem_ofFn] at hget2
        exact hi_ne (hget1.trans hget2.symm)
      · have hlen_lt : (pairRec k).2.length < (pairRec j).2.length := hpair_mono hgt
        have hle := hpref.length_le
        dsimp only at hle
        omega
    refine ⟨Set.range fun k : ℕ ↦ (pairRec k).2, ?_, ?_, Or.inr hanti⟩
    · rintro _ ⟨k, rfl⟩
      exact (hpair_inv k).2.1
    · exact Set.infinite_range_of_injective
        (fun j k h ↦ hpair_mono.injective (congr_arg List.length h))

/-- Given a family $\mathcal F$ of fewer than $\mathfrak c$ sets $I \subseteq \mathbb Q$ each of
which has a prefix chain or prefix anti-chain as $\varphi(I)$, there exists $\rho \in 2^\omega$
such that $B(\alpha, \rho)$ is almost disjoint from every $I \in \mathcal F$. -/
theorem exists_branch_almostDisjoint {ℱ : Set (Set ℚ)} (hℱ_card : #ℱ < Cardinal.continuum)
    (hℱ_chain : ∀ I ∈ ℱ, IsPrefixChain (phiMap '' I) ∨ IsPrefixAntiChain (phiMap '' I)) :
    ∃ ρ : ℕ → Bool,
      ∀ α : {α : Ordinal.{0} // α < Cardinal.boundingNumber.ord},
        ∀ I ∈ ℱ, AlmostDisjoint (badBranchSet α ρ) I := by
  classical
  let BadBranch : Set ℚ → Set (ℕ → Bool) := fun I ↦
    {ρ : ℕ → Bool | {n : ℕ | branchPrefix ρ n ∈ phiMap '' I}.Infinite}
  have hsub : ∀ I ∈ ℱ, (BadBranch I).Subsingleton := by
    intro I hI ρ₁ hρ₁ ρ₂ hρ₂
    rcases hℱ_chain I hI with hch | hach
    · by_contra hne
      have hex_k : ∃ k : ℕ, ρ₁ k ≠ ρ₂ k := by
        by_contra! hall
        exact hne (funext hall)
      obtain ⟨k, hk⟩ := hex_k
      obtain ⟨n₁, hn₁_mem, hn₁_gt⟩ := (hρ₁.sdiff (Set.finite_lt_nat (k + 1))).nonempty
      obtain ⟨n₂, hn₂_mem, hn₂_gt⟩ := (hρ₂.sdiff (Set.finite_lt_nat (k + 1))).nonempty
      have hkn₁ : k < n₁ := by have : k + 1 ≤ n₁ := Nat.not_lt.mp hn₁_gt; omega
      have hkn₂ : k < n₂ := by have : k + 1 ≤ n₂ := Nat.not_lt.mp hn₂_gt; omega
      let s₁ := branchPrefix ρ₁ n₁
      let s₂ := branchPrefix ρ₂ n₂
      have hnot_12 : ¬ s₁ <+: s₂ := by
        intro hp
        have hget := List.IsPrefix.getElem hp (i := k) (by simp [s₁, branchPrefix, hkn₁])
        simp only [s₁, s₂, branchPrefix, List.getElem_ofFn] at hget
        exact hk hget
      have hnot_21 : ¬ s₂ <+: s₁ := by
        intro hp
        have hget := List.IsPrefix.getElem hp (i := k) (by simp [s₂, branchPrefix, hkn₂])
        simp only [s₁, s₂, branchPrefix, List.getElem_ofFn] at hget
        exact hk hget.symm
      exact (hch s₁ hn₁_mem s₂ hn₂_mem).elim hnot_12 hnot_21
    · exfalso
      obtain ⟨n₁, hn₁⟩ := hρ₁.nonempty
      obtain ⟨n₂, hn₂, hn₂_ne⟩ := (hρ₁.sdiff (Set.finite_singleton n₁)).nonempty
      rw [Set.mem_singleton_iff] at hn₂_ne
      rcases lt_or_gt_of_ne hn₂_ne with hlt | hgt
      · have hs_ne : branchPrefix ρ₁ n₂ ≠ branchPrefix ρ₁ n₁ := by
          intro heq
          have := congr_arg List.length heq
          simp [branchPrefix] at this
          omega
        exact hach _ hn₂ _ hn₁ hs_ne (branchPrefix_isPrefix_of_le ρ₁ hlt.le)
      · have hs_ne : branchPrefix ρ₁ n₁ ≠ branchPrefix ρ₁ n₂ := by
          intro heq
          have := congr_arg List.length heq
          simp [branchPrefix] at this
          omega
        exact hach _ hn₁ _ hn₂ hs_ne (branchPrefix_isPrefix_of_le ρ₁ hgt.le)
  have hunion_lt : #(⋃ I ∈ ℱ, BadBranch I) < #(ℕ → Bool) := by
    have hcont : #(ℕ → Bool) = Cardinal.continuum := by
      rw [Cardinal.mk_pi, Cardinal.prod_const, Cardinal.mk_bool, Cardinal.mk_denumerable ℕ,
        Cardinal.lift_id, Cardinal.lift_id]
      rfl
    rw [hcont]
    calc #(⋃ I ∈ ℱ, BadBranch I)
        ≤ #ℱ * ⨆ I : ℱ, #(BadBranch I.1) := Cardinal.mk_biUnion_le _ _
      _ ≤ #ℱ * 1 := by
          gcongr
          exact ciSup_le' fun I ↦
            Cardinal.le_one_iff_subsingleton.mpr ⟨fun a b ↦ Subtype.ext (hsub I.1 I.2 a.2 b.2)⟩
      _ = #ℱ := mul_one _
      _ < Cardinal.continuum := hℱ_card
  have hex_ρ : (Set.univ \ ⋃ I ∈ ℱ, BadBranch I).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact not_lt_of_ge (Cardinal.mk_le_mk_of_subset hemp)
      (by simpa using hunion_lt)
  obtain ⟨ρ, _, hρ_good⟩ := hex_ρ
  refine ⟨ρ, fun α I hI ↦ ?_⟩
  have hfin_n : {n : ℕ | branchPrefix ρ n ∈ phiMap '' I}.Finite := by
    by_contra hinf
    exact hρ_good (Set.mem_iUnion₂.mpr ⟨I, hI, hinf⟩)
  rw [almostDisjoint_iff]
  have hsub_inter : badBranchSet α ρ ∩ I ⊆
      ⋃ n ∈ hfin_n.toFinset,
        (Q_part (branchPrefix ρ n) ∩ {q : ℚ | enumRat.symm q < unboundedFam α n}) := by
    intro q ⟨hqB, hqI⟩
    obtain ⟨n, hqQ, hq_lt⟩ := mem_badBranchSet_iff.mp hqB
    refine Set.mem_iUnion₂.mpr ⟨n, hfin_n.mem_toFinset.mpr ?_, hqQ, hq_lt⟩
    exact ⟨q, hqI, mem_Q_part_iff_phiMap_eq.mp hqQ⟩
  refine ((Finset.finite_toSet hfin_n.toFinset).biUnion fun n _ ↦ ?_).subset hsub_inter
  exact ((Set.finite_lt_nat (unboundedFam α n)).preimage
    enumRat.symm.injective.injOn).inter_of_right _

end

end Papers.arxiv_2509_22590
