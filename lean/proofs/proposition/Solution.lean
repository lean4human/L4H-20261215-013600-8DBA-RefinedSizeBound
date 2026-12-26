import Target

open scoped BigOperators

/-!
  Proof of wishpool_target_prop (Frankl Theorem 1.3(i) / Theorem 22, JCTB 136 (2019), 222-248,
  dualized from r-wise intersecting to r-wise union families).
-/

private def IsDownSet {n : ℕ} (H : Family n) : Prop :=
  ∀ A ∈ H, ∀ B : Finset (Fin n), B ⊆ A → B ∈ H

private def noHole {n : ℕ} (H : Family n) (k : ℕ) : Prop :=
  ∀ Z : Finset (Fin n), Z.card = k → ¬ H ⊆ braceDaykin Z

private def downClosure {n : ℕ} (F : Family n) : Family n :=
  Finset.univ.powerset.filter fun B => ∃ A ∈ F, B ⊆ A

private lemma mem_downClosure {n : ℕ} {F : Family n} {B : Finset (Fin n)} :
    B ∈ downClosure F ↔ ∃ A ∈ F, B ⊆ A := by
  simp [downClosure]

private lemma subset_downClosure {n : ℕ} (F : Family n) : F ⊆ downClosure F := by
  intro A hA
  exact mem_downClosure.mpr ⟨A, hA, Finset.Subset.refl A⟩

private lemma downClosure_isDownSet {n : ℕ} (F : Family n) : IsDownSet (downClosure F) := by
  intro A hA B hBA
  rcases mem_downClosure.mp hA with ⟨C, hC, hAC⟩
  exact mem_downClosure.mpr ⟨C, hC, hBA.trans hAC⟩

private lemma downClosure_covering {n : ℕ} {F : Family n} (h : covering F) :
    covering (downClosure F) := by
  intro x
  rcases h x with ⟨A, hA, hxA⟩
  exact ⟨A, subset_downClosure F hA, hxA⟩

private lemma downClosure_unionDeficit {n r d : ℕ} {F : Family n}
    (h : unionDeficitAtLeast F r d) : unionDeficitAtLeast (downClosure F) r d := by
  intro A hA
  choose B hBF hAB using fun i => mem_downClosure.mp (hA i)
  have hsub : Finset.univ.biUnion A ⊆ Finset.univ.biUnion B := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨i, hi, hxi⟩
    exact Finset.mem_biUnion.mpr ⟨i, hi, hAB i hxi⟩
  have hcard : (Finset.univ.biUnion A).card ≤ (Finset.univ.biUnion B).card :=
    Finset.card_le_card hsub
  have hB := h B hBF
  omega

private lemma downClosure_noHole {n k : ℕ} {F : Family n} (h : noHole F k) :
    noHole (downClosure F) k := by
  intro Z hZ hsub
  exact h Z hZ ((subset_downClosure F).trans hsub)

private lemma singleton_mem_of_covering {n : ℕ} {H : Family n}
    (hd : IsDownSet H) (hc : covering H) (x : Fin n) : ({x} : Finset (Fin n)) ∈ H := by
  rcases hc x with ⟨A, hA, hxA⟩
  exact hd A hA {x} (Finset.singleton_subset_iff.mpr hxA)

private lemma empty_mem_of_nonempty {n : ℕ} {H : Family n}
    (hd : IsDownSet H) (hne : H.Nonempty) : (∅ : Finset (Fin n)) ∈ H := by
  rcases hne with ⟨A, hA⟩
  exact hd A hA ∅ (Finset.empty_subset A)

private lemma mem_braceDaykin {n : ℕ} {Z A : Finset (Fin n)} :
    A ∈ braceDaykin Z ↔ (A ∩ Z).card ≤ 1 := by
  simp [braceDaykin]

private lemma not_subset_braceDaykin_of_pair {n : ℕ} {H : Family n} {Z : Finset (Fin n)}
    {x y : Fin n} (hxy : x ≠ y) (hx : x ∈ Z) (hy : y ∈ Z) (hmem : ({x, y} : Finset (Fin n)) ∈ H) :
    ¬ H ⊆ braceDaykin Z := by
  intro hsub
  have hb : (({x, y} : Finset (Fin n)) ∩ Z).card ≤ 1 := mem_braceDaykin.mp (hsub hmem)
  have heq : ({x, y} : Finset (Fin n)) ∩ Z = {x, y} := by
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, and_iff_left_iff_imp]
    rintro (rfl | rfl) <;> assumption
  rw [heq, Finset.card_pair hxy] at hb
  omega

private lemma exists_pair_of_not_subset_braceDaykin {n : ℕ} {H : Family n} {Z : Finset (Fin n)}
    (hd : IsDownSet H) (h : ¬ H ⊆ braceDaykin Z) :
    ∃ x ∈ Z, ∃ y ∈ Z, x ≠ y ∧ ({x, y} : Finset (Fin n)) ∈ H := by
  classical
  have hex : ∃ A ∈ H, A ∉ braceDaykin Z := by
    by_contra hall
    push Not at hall
    exact h hall
  rcases hex with ⟨A, hA, hnot⟩
  have hgt : 1 < (A ∩ Z).card := by
    have := mt mem_braceDaykin.mpr hnot
    omega
  rcases Finset.one_lt_card.mp hgt with ⟨x, hx, y, hy, hxy⟩
  have hsub : ({x, y} : Finset (Fin n)) ⊆ A := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact (Finset.mem_inter.mp hx).1
    · exact (Finset.mem_inter.mp hy).1
  exact ⟨x, (Finset.mem_inter.mp hx).2, y, (Finset.mem_inter.mp hy).2, hxy, hd A hA {x, y} hsub⟩

private lemma cross_union_pair_bound {α : Type*} [DecidableEq α]
    (M : Finset α) (A B : Finset (Finset α))
    (hA : A ⊆ M.powerset) (hB : B ⊆ M.powerset)
    (hcu : ∀ a ∈ A, ∀ b ∈ B, a ∪ b ≠ M) :
    A.card + B.card ≤ 2 ^ M.card := by
  have hsub : A.image (fun a => M \ a) ⊆ M.powerset \ B := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨a, haA, rfl⟩
    have haM : a ⊆ M := Finset.mem_powerset.mp (hA haA)
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset, ?_⟩
    intro hmemB
    apply hcu a haA (M \ a) hmemB
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (hxa | ⟨hxM, _⟩)
      · exact haM hxa
      · exact hxM
    · intro hxM
      by_cases hxa : x ∈ a
      · exact Or.inl hxa
      · exact Or.inr ⟨hxM, hxa⟩
  have hinj : Set.InjOn (fun a => M \ a) A := by
    intro a₁ ha₁ a₂ ha₂ heq
    dsimp at heq
    have h₁ : a₁ ⊆ M := Finset.mem_powerset.mp (hA ha₁)
    have h₂ : a₂ ⊆ M := Finset.mem_powerset.mp (hA ha₂)
    ext x
    constructor
    · intro hx
      by_contra hx2
      have hmem : x ∈ M \ a₂ := Finset.mem_sdiff.mpr ⟨h₁ hx, hx2⟩
      rw [← heq] at hmem
      exact (Finset.mem_sdiff.mp hmem).2 hx
    · intro hx
      by_contra hx1
      have hmem : x ∈ M \ a₁ := Finset.mem_sdiff.mpr ⟨h₂ hx, hx1⟩
      rw [heq] at hmem
      exact (Finset.mem_sdiff.mp hmem).2 hx
  have hc1 : A.card = (A.image (fun a => M \ a)).card := (Finset.card_image_of_injOn hinj).symm
  have hc2 : (A.image (fun a => M \ a)).card ≤ (M.powerset \ B).card := Finset.card_le_card hsub
  have hc3 : (M.powerset \ B).card = M.powerset.card - B.card := Finset.card_sdiff_of_subset hB
  have hc4 : B.card ≤ M.powerset.card := Finset.card_le_card hB
  have hc5 : M.powerset.card = 2 ^ M.card := Finset.card_powerset M
  omega

private lemma cross_union_pair_from_tuple {α : Type*} [DecidableEq α] {k : ℕ}
    (M : Finset α) (G : Fin k → Finset (Finset α))
    (hne : ∀ i, (G i).Nonempty)
    (hsub : ∀ i, G i ⊆ M.powerset)
    (hcu : ∀ f : Fin k → Finset α, (∀ i, f i ∈ G i) → Finset.univ.biUnion f ≠ M)
    {i j : Fin k} (hij : i ≠ j) :
    (G i).card + (G j).card ≤ 2 ^ M.card := by
  classical
  refine cross_union_pair_bound M (G i) (G j) (hsub i) (hsub j) ?_
  intro a ha b hb hEq
  choose w hw using hne
  let f : Fin k → Finset α := fun t => if t = i then a else if t = j then b else w t
  have hf : ∀ t, f t ∈ G t := by
    intro t
    dsimp [f]
    split_ifs with h1 h2
    · subst h1; exact ha
    · subst h2; exact hb
    · exact hw t
  apply hcu f hf
  apply Finset.Subset.antisymm
  · refine Finset.biUnion_subset.mpr ?_
    intro t _
    exact Finset.mem_powerset.mp (hsub t (hf t))
  · intro x hxM
    have hxab : x ∈ a ∪ b := hEq ▸ hxM
    rcases Finset.mem_union.mp hxab with hxa | hxb
    · refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
      simp [f, hxa]
    · refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ?_⟩
      simp [f, hij.symm, hxb]

private lemma cyclic_pair_sum_bound {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (w : ι → ℕ) (B : ℕ) (hS : 2 ≤ S.card)
    (hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → w x + w y ≤ B) :
    2 * ∑ x ∈ S, w x ≤ S.card * B := by
  have hdouble :
      ∑ x ∈ S, ∑ y ∈ S.erase x, (w x + w y) ≤ ∑ x ∈ S, ∑ _y ∈ S.erase x, B := by
    refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => ?_
    have hyS : y ∈ S := Finset.mem_of_mem_erase hy
    have hne : x ≠ y := (Finset.ne_of_mem_erase hy).symm
    exact hpair x hx y hyS hne
  have hlhs :
      ∑ x ∈ S, ∑ y ∈ S.erase x, (w x + w y) = 2 * (S.card - 1) * ∑ x ∈ S, w x := by
    have h1 : ∀ x ∈ S,
        ∑ y ∈ S.erase x, (w x + w y) = (S.card - 1) * w x + (∑ y ∈ S, w y - w x) := by
      intro x hx
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem hx, smul_eq_mul]
      have hsum_er : ∑ y ∈ S.erase x, w y + w x = ∑ y ∈ S, w y :=
        Finset.sum_erase_add S w hx
      omega
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h2 : ∀ x ∈ S, w x ≤ ∑ y ∈ S, w y :=
      fun x hx => Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx
    have hsub_sum :
        ∑ x ∈ S, (∑ y ∈ S, w y - w x) + ∑ x ∈ S, w x = S.card * ∑ y ∈ S, w y := by
      rw [← Finset.sum_add_distrib]
      have : ∑ x ∈ S, (∑ y ∈ S, w y - w x + w x) = ∑ _x ∈ S, ∑ y ∈ S, w y := by
        refine Finset.sum_congr rfl fun x hx => ?_
        exact Nat.sub_add_cancel (h2 x hx)
      rw [this, Finset.sum_const, smul_eq_mul]
    have hcard_pos : 1 ≤ S.card := by omega
    have hkey : 2 * (S.card - 1) * ∑ x ∈ S, w x + ∑ x ∈ S, w x =
        (S.card - 1) * ∑ x ∈ S, w x + S.card * ∑ y ∈ S, w y := by
      calc 2 * (S.card - 1) * ∑ x ∈ S, w x + ∑ x ∈ S, w x
          = ((S.card - 1) + ((S.card - 1) + 1)) * ∑ x ∈ S, w x := by
            rw [show 2 * (S.card - 1) = (S.card - 1) + (S.card - 1) by omega,
                Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
        _ = ((S.card - 1) + S.card) * ∑ x ∈ S, w x := by
            rw [Nat.sub_add_cancel hcard_pos]
        _ = (S.card - 1) * ∑ x ∈ S, w x + S.card * ∑ x ∈ S, w x := Nat.add_mul _ _ _
    omega
  have hrhs : ∑ x ∈ S, ∑ _y ∈ S.erase x, B = S.card * (S.card - 1) * B := by
    have : ∀ x ∈ S, ∑ _y ∈ S.erase x, B = (S.card - 1) * B := by
      intro x hx
      rw [Finset.sum_const, Finset.card_erase_of_mem hx, smul_eq_mul]
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, Nat.mul_assoc]
  rw [hlhs, hrhs] at hdouble
  have hm_pos : 0 < S.card - 1 := by omega
  have hdouble' : (S.card - 1) * (2 * ∑ x ∈ S, w x) ≤ (S.card - 1) * (S.card * B) := by
    calc (S.card - 1) * (2 * ∑ x ∈ S, w x)
        = 2 * (S.card - 1) * ∑ x ∈ S, w x := by rw [← Nat.mul_assoc, Nat.mul_comm (S.card - 1) 2]
      _ ≤ S.card * (S.card - 1) * B := hdouble
      _ = (S.card - 1) * (S.card * B) := by
          rw [Nat.mul_assoc, Nat.mul_comm S.card ((S.card - 1) * B), Nat.mul_assoc,
              Nat.mul_comm B S.card]
  exact Nat.le_of_mul_le_mul_left hdouble' hm_pos

private lemma cross_union_tuple_sum_bound {α : Type*} [DecidableEq α] {k : ℕ}
    (hk : 2 ≤ k) (M : Finset α) (G : Fin k → Finset (Finset α))
    (hne : ∀ i, (G i).Nonempty)
    (hsub : ∀ i, G i ⊆ M.powerset)
    (hcu : ∀ f : Fin k → Finset α, (∀ i, f i ∈ G i) → Finset.univ.biUnion f ≠ M) :
    2 * ∑ i : Fin k, (G i).card ≤ k * 2 ^ M.card := by
  have hS : 2 ≤ (Finset.univ : Finset (Fin k)).card := by simpa using hk
  have h := cyclic_pair_sum_bound (Finset.univ : Finset (Fin k))
    (fun i => (G i).card) (2 ^ M.card) hS
    (fun i _ j _ hij => cross_union_pair_from_tuple M G hne hsub hcu hij)
  simpa using h

private lemma two_wise_union_bound {n : ℕ} (G : Family n)
    (h : unionDeficitAtLeast G 2 1) : 2 * G.card ≤ 2 ^ n := by
  have hsub : G ⊆ (Finset.univ : Finset (Fin n)).powerset := fun A _ =>
    Finset.mem_powerset.mpr (Finset.subset_univ A)
  have hcu : ∀ a ∈ G, ∀ b ∈ G, a ∪ b ≠ Finset.univ := by
    intro a ha b hb heq
    let f : Fin 2 → Finset (Fin n) := fun i => if i.val = 0 then a else b
    have hf : ∀ i, f i ∈ G := by
      intro i
      dsimp [f]
      split_ifs <;> assumption
    have hdef := h f hf
    have hbi : Finset.univ.biUnion f = Finset.univ := by
      apply Finset.Subset.antisymm (Finset.subset_univ _)
      intro x _
      have hxab : x ∈ a ∪ b := heq ▸ Finset.mem_univ x
      rcases Finset.mem_union.mp hxab with hxa | hxb
      · exact Finset.mem_biUnion.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, by simp [f, hxa]⟩
      · exact Finset.mem_biUnion.mpr ⟨⟨1, by omega⟩, Finset.mem_univ _, by simp [f, hxb]⟩
    rw [hbi, Finset.card_univ, Fintype.card_fin] at hdef
    omega
  have hp := cross_union_pair_bound (Finset.univ : Finset (Fin n)) G G hsub hsub hcu
  simp only [Finset.card_univ, Fintype.card_fin] at hp
  omega

private lemma no_cover_of_le_pos {n r : ℕ} (hn : 1 ≤ n) (hle : n ≤ r) {H : Family n}
    (hd : IsDownSet H) (hc : covering H) (hu : unionDeficitAtLeast H r 1) : False := by
  have hne : H.Nonempty := ⟨{⟨0, by omega⟩}, singleton_mem_of_covering hd hc ⟨0, by omega⟩⟩
  let f : Fin r → Finset (Fin n) := fun i =>
    if h : i.val < n then {⟨i.val, h⟩} else ∅
  have hf : ∀ i, f i ∈ H := by
    intro i
    dsimp [f]
    split_ifs with h
    · exact singleton_mem_of_covering hd hc ⟨i.val, h⟩
    · exact empty_mem_of_nonempty hd hne
  have hbi : Finset.univ.biUnion f = Finset.univ := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact ⟨⟨x.val, by omega⟩, by simp [f, x.isLt]⟩
  have hdef := hu f hf
  rw [hbi, Finset.card_univ, Fintype.card_fin] at hdef
  omega

private lemma card_le_of_unionDeficit {n r : ℕ} (hr : 1 ≤ r) {H : Family n}
    (hd : IsDownSet H) (hc : covering H) (hu : unionDeficitAtLeast H r 1)
    {A : Finset (Fin n)} (hA : A ∈ H) : A.card + (r - 1) + 1 ≤ n := by
  classical
  have hmiss_card : (Finset.univ \ A).card = n - A.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin]
  by_contra hlt
  push Not at hlt
  have hle : (Finset.univ \ A).card ≤ r - 1 := by omega
  let e : ↥(Finset.univ \ A) ≃ Fin (Finset.univ \ A).card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe _)
  let f : Fin r → Finset (Fin n) := fun i =>
    if i.val = 0 then A
    else if hi : i.val - 1 < (Finset.univ \ A).card then {(e.symm ⟨i.val - 1, hi⟩).val}
    else ∅
  have hf : ∀ i, f i ∈ H := by
    intro i
    dsimp [f]
    split_ifs with h0 hi
    · exact hA
    · exact singleton_mem_of_covering hd hc _
    · exact empty_mem_of_nonempty hd ⟨A, hA⟩
  have hbi : Finset.univ.biUnion f = Finset.univ := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    by_cases hxA : x ∈ A
    · exact ⟨⟨0, by omega⟩, by simp [f, hxA]⟩
    · have hxS : x ∈ Finset.univ \ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxA⟩
      let idx := e ⟨x, hxS⟩
      have hidx_lt : idx.val + 1 < r := by
        have := idx.isLt
        omega
      refine ⟨⟨idx.val + 1, hidx_lt⟩, ?_⟩
      have heq_s : (e.symm ⟨idx.val, idx.isLt⟩).val = x :=
        congrArg Subtype.val (e.symm_apply_apply ⟨x, hxS⟩)
      have hval : f ⟨idx.val + 1, hidx_lt⟩ = {(e.symm ⟨idx.val, idx.isLt⟩).val} := by
        dsimp only [f]
        simp [idx.isLt]
      rw [hval, Finset.mem_singleton]
      exact heq_s.symm
  have hdef := hu f hf
  rw [hbi, Finset.card_univ, Fintype.card_fin] at hdef
  omega

private lemma no_cover_of_eq_succ {n r : ℕ} (hn : n = r + 1) (hr : 1 ≤ r) {H : Family n}
    (hd : IsDownSet H) (hc : covering H) (hu : unionDeficitAtLeast H r 1)
    (hh : noHole H (r + 1)) : False := by
  have hZ : (Finset.univ : Finset (Fin n)).card = r + 1 := by
    rw [Finset.card_univ, Fintype.card_fin, hn]
  apply hh Finset.univ hZ
  intro A hA
  have hcard := card_le_of_unionDeficit hr hd hc hu hA
  exact mem_braceDaykin.mpr (by rw [Finset.inter_univ]; omega)

private lemma intersecting_pairs_card_le_three {α : Type*} [DecidableEq α]
    (P : Finset (Finset α))
    (hcard : ∀ A ∈ P, A.card = 2)
    (hint : ∀ A ∈ P, ∀ B ∈ P, (A ∩ B).Nonempty)
    (hnocommon : ∀ x : α, ∃ A ∈ P, x ∉ A) :
    P.card ≤ 3 := by
  classical
  by_cases hne : P.Nonempty
  · rcases hne with ⟨A, hA⟩
    rcases Finset.card_eq_two.mp (hcard A hA) with ⟨x, y, hxy, rfl⟩
    rcases hnocommon x with ⟨B, hB, hxB⟩
    have hyB : y ∈ B := by
      rcases hint {x, y} hA B hB with ⟨z, hz⟩
      rcases Finset.mem_inter.mp hz with ⟨hz1, hz2⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
      rcases hz1 with rfl | rfl
      · exact absurd hz2 hxB
      · exact hz2
    have hBeq : ∃ z, z ≠ x ∧ z ≠ y ∧ B = {y, z} := by
      rcases Finset.card_eq_two.mp (hcard B hB) with ⟨u, v, huv, hBuv⟩
      rw [hBuv] at hyB hxB
      simp only [Finset.mem_insert, Finset.mem_singleton] at hyB hxB
      rcases hyB with rfl | rfl
      · exact ⟨v, fun hv => hxB (Or.inr hv.symm), huv.symm, hBuv⟩
      · exact ⟨u, fun hu => hxB (Or.inl hu.symm), huv, by rw [hBuv, Finset.pair_comm]⟩
    rcases hBeq with ⟨z, hzx, hzy, rfl⟩
    have hsub : P ⊆ {{x, y}, {y, z}, {x, z}} := by
      intro C hC
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hxC : x ∈ C
      · by_cases hyC : y ∈ C
        · left
          refine (Finset.eq_of_subset_of_card_le ?_ (by rw [hcard C hC, Finset.card_pair hxy])).symm
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl <;> assumption
        · right; right
          have hzC : z ∈ C := by
            rcases hint {y, z} hB C hC with ⟨w, hw⟩
            rcases Finset.mem_inter.mp hw with ⟨hw1, hw2⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw1
            rcases hw1 with rfl | rfl
            · exact absurd hw2 hyC
            · exact hw2
          refine (Finset.eq_of_subset_of_card_le ?_ (by rw [hcard C hC, Finset.card_pair hzx.symm])).symm
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl <;> assumption
      · right; left
        have hyC : y ∈ C := by
          rcases hint {x, y} hA C hC with ⟨w, hw⟩
          rcases Finset.mem_inter.mp hw with ⟨hw1, hw2⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw1
          rcases hw1 with rfl | rfl
          · exact absurd hw2 hxC
          · exact hw2
        rcases hnocommon y with ⟨D, hD, hyD⟩
        have hxD : x ∈ D := by
          rcases hint {x, y} hA D hD with ⟨w, hw⟩
          rcases Finset.mem_inter.mp hw with ⟨hw1, hw2⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw1
          rcases hw1 with rfl | rfl
          · exact hw2
          · exact absurd hw2 hyD
        have hzD : z ∈ D := by
          rcases hint {y, z} hB D hD with ⟨w, hw⟩
          rcases Finset.mem_inter.mp hw with ⟨hw1, hw2⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw1
          rcases hw1 with rfl | rfl
          · exact absurd hw2 hyD
          · exact hw2
        have hDeq : D = {x, z} := by
          refine (Finset.eq_of_subset_of_card_le ?_
            (by rw [hcard D hD, Finset.card_pair hzx.symm])).symm
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl <;> assumption
        have hzC : z ∈ C := by
          rcases hint D hD C hC with ⟨w, hw⟩
          rw [hDeq] at hw
          rcases Finset.mem_inter.mp hw with ⟨hw1, hw2⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw1
          rcases hw1 with rfl | rfl
          · exact absurd hw2 hxC
          · exact hw2
        refine (Finset.eq_of_subset_of_card_le ?_ (by rw [hcard C hC, Finset.card_pair hzy.symm])).symm
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption
    calc P.card ≤ ({{x, y}, {y, z}, {x, z}} : Finset (Finset α)).card := Finset.card_le_card hsub
      _ ≤ 3 := by
        calc ({{x, y}, {y, z}, {x, z}} : Finset (Finset α)).card
            ≤ ({{y, z}, {x, z}} : Finset (Finset α)).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({{x, z}} : Finset (Finset α)).card + 1 + 1 := by
              have := Finset.card_insert_le ({y, z} : Finset α) {{x, z}}
              omega
          _ = 3 := by simp
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

private lemma base_case_r_add_two {n r : ℕ} (hn : n = r + 2) (hr : 3 ≤ r) {H : Family n}
    (hd : IsDownSet H) (hc : covering H) (hu : unionDeficitAtLeast H r 1)
    (hh : noHole H (r + 1)) : H.card ≤ r + 6 := by
  classical
  let H0 := H.filter fun A => A.card = 0
  let H1 := H.filter fun A => A.card = 1
  let H2 := H.filter fun A => A.card = 2
  have hpart : H ⊆ H0 ∪ H1 ∪ H2 := by
    intro A hA
    have hle : A.card ≤ 2 := by
      have := card_le_of_unionDeficit (by omega) hd hc hu hA
      omega
    simp only [Finset.mem_union, H0, H1, H2, Finset.mem_filter]
    rcases (show A.card = 0 ∨ A.card = 1 ∨ A.card = 2 by omega) with h | h | h
    · exact Or.inl (Or.inl ⟨hA, h⟩)
    · exact Or.inl (Or.inr ⟨hA, h⟩)
    · exact Or.inr ⟨hA, h⟩
  have h0 : H0.card ≤ 1 := by
    have hsub : H0 ⊆ {∅} := by
      intro A hA
      simp only [Finset.mem_singleton]
      exact Finset.card_eq_zero.mp (Finset.mem_filter.mp hA).2
    simpa using Finset.card_le_card hsub
  have h1 : H1.card ≤ r + 2 := by
    have hsub : H1 ⊆ Finset.univ.image (fun x : Fin n => ({x} : Finset (Fin n))) := by
      intro A hA
      rcases Finset.card_eq_one.mp (Finset.mem_filter.mp hA).2 with ⟨x, rfl⟩
      exact Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩
    calc H1.card ≤ (Finset.univ.image (fun x : Fin n => ({x} : Finset (Fin n)))).card :=
          Finset.card_le_card hsub
      _ ≤ Finset.univ.card := Finset.card_image_le
      _ = r + 2 := by rw [Finset.card_univ, Fintype.card_fin, hn]
  have h2 : H2.card ≤ 3 := by
    refine intersecting_pairs_card_le_three H2 ?_ ?_ ?_
    · intro A hA; exact (Finset.mem_filter.mp hA).2
    · intro A hA B hB
      by_contra hdisj
      rw [Finset.not_nonempty_iff_eq_empty] at hdisj
      have hcardAB : (A ∪ B).card = 4 := by
        have := Finset.card_union_add_card_inter A B
        rw [hdisj, Finset.card_empty, (Finset.mem_filter.mp hA).2, (Finset.mem_filter.mp hB).2] at this
        omega
      let S := Finset.univ \ (A ∪ B)
      have hScard : S.card = r - 2 := by
        have hsd := Finset.card_sdiff_of_subset (Finset.subset_univ (A ∪ B))
        have hsd' : S.card = n - 4 := by
          simpa [S, Finset.card_univ, Fintype.card_fin, hcardAB] using hsd
        omega
      let e : ↥S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
      let f : Fin r → Finset (Fin n) := fun i =>
        if i.val = 0 then A
        else if i.val = 1 then B
        else if hi : i.val - 2 < S.card then {(e.symm ⟨i.val - 2, hi⟩).val}
        else ∅
      have hf : ∀ i, f i ∈ H := by
        intro i
        dsimp [f]
        split_ifs with h0 h1 hi
        · exact (Finset.mem_filter.mp hA).1
        · exact (Finset.mem_filter.mp hB).1
        · exact singleton_mem_of_covering hd hc _
        · exact empty_mem_of_nonempty hd ⟨A, (Finset.mem_filter.mp hA).1⟩
      have hbi : Finset.univ.biUnion f = Finset.univ := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
        by_cases hxA : x ∈ A
        · exact ⟨⟨0, by omega⟩, by simp [f, hxA]⟩
        · by_cases hxB : x ∈ B
          · exact ⟨⟨1, by omega⟩, by simp [f, hxB]⟩
          · have hxS : x ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by simp [hxA, hxB]⟩
            let idx := e ⟨x, hxS⟩
            refine ⟨⟨idx.val + 2, by have := idx.isLt; omega⟩, ?_⟩
            have heq_s : (e.symm ⟨idx.val, idx.isLt⟩).val = x :=
              congrArg Subtype.val (e.symm_apply_apply ⟨x, hxS⟩)
            have hval : f ⟨idx.val + 2, by have := idx.isLt; omega⟩ = {(e.symm ⟨idx.val, idx.isLt⟩).val} := by
              dsimp only [f]
              simp [show idx.val + 2 ≠ 1 by omega, idx.isLt]
            rw [hval, Finset.mem_singleton]
            exact heq_s.symm
      have hdef := hu f hf
      rw [hbi, Finset.card_univ, Fintype.card_fin] at hdef
      omega
    · intro x
      have hZcard : (Finset.univ.erase x).card = r + 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin, hn]
        omega
      by_contra hall
      push Not at hall
      apply hh (Finset.univ.erase x) hZcard
      intro A hA
      have hle : A.card ≤ 2 := by
        have := card_le_of_unionDeficit (by omega) hd hc hu hA
        omega
      refine mem_braceDaykin.mpr ?_
      by_cases hA2 : A.card = 2
      · have hxA : x ∈ A := hall A (Finset.mem_filter.mpr ⟨hA, hA2⟩)
        have : A ∩ Finset.univ.erase x = A.erase x := by
          ext w; simp [and_comm]
        rw [this, Finset.card_erase_of_mem hxA, hA2]
      · have : (A ∩ Finset.univ.erase x).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
        omega
  calc H.card ≤ (H0 ∪ H1 ∪ H2).card := Finset.card_le_card hpart
    _ ≤ (H0 ∪ H1).card + H2.card := Finset.card_union_le _ _
    _ ≤ H0.card + H1.card + H2.card := by have := Finset.card_union_le H0 H1; omega
    _ ≤ r + 6 := by omega

private def shiftSet {n : ℕ} (i j : Fin n) (A : Finset (Fin n)) : Finset (Fin n) :=
  if i ∈ A ∧ j ∉ A then insert j (A.erase i) else A

private def shiftOp {n : ℕ} (i j : Fin n) (H : Family n) : Family n :=
  H.image fun A => if shiftSet i j A ∈ H then A else shiftSet i j A

private def shiftWeight {n : ℕ} (H : Family n) : ℕ :=
  ∑ A ∈ H, ∑ x ∈ A, x.val

private def IsShifted {n : ℕ} (H : Family n) : Prop :=
  ∀ i j : Fin n, i < j → ∀ A ∈ H, i ∈ A → j ∉ A → insert j (A.erase i) ∈ H

private lemma shiftSet_weight_lt {n : ℕ} {i j : Fin n} (hij : i < j) {A : Finset (Fin n)}
    (hi : i ∈ A) (hj : j ∉ A) :
    ∑ x ∈ A, x.val < ∑ x ∈ shiftSet i j A, x.val := by
  have hs : shiftSet i j A = insert j (A.erase i) := by simp [shiftSet, hi, hj]
  rw [hs, Finset.sum_insert]
  · have hsum : ∑ x ∈ A.erase i, x.val + i.val = ∑ x ∈ A, x.val :=
      Finset.sum_erase_add A (fun x => x.val) hi
    have hlt : i.val < j.val := hij
    omega
  · intro hmem
    exact hj (Finset.mem_of_mem_erase hmem)

private lemma shiftSet_inj_on_moved {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    {A B : Finset (Fin n)} (hA : i ∈ A ∧ j ∉ A) (hB : i ∈ B ∧ j ∉ B)
    (heq : insert j (A.erase i) = insert j (B.erase i)) : A = B := by
  ext x
  by_cases hxi : x = i
  · subst hxi; simp [hA.1, hB.1]
  · by_cases hxj : x = j
    · subst hxj; simp [hA.2, hB.2]
    · have := Finset.ext_iff.mp heq x
      simpa [hxi, hxj] using this

private lemma shiftOp_injOn {n : ℕ} {i j : Fin n} (hij : i ≠ j) (H : Family n) :
    Set.InjOn (fun A => if shiftSet i j A ∈ H then A else shiftSet i j A) H := by
  intro A hA B hB heq
  dsimp at heq
  split_ifs at heq with hsA hsB hsB
  · exact heq
  · exact absurd (heq ▸ hA) hsB
  · exact absurd (heq.symm ▸ hB) hsA
  · by_cases hAm : i ∈ A ∧ j ∉ A
    · by_cases hBm : i ∈ B ∧ j ∉ B
      · simp only [shiftSet, hAm, hBm] at heq
        exact shiftSet_inj_on_moved hij hAm hBm heq
      · have heq' : shiftSet i j A = B := by simpa [shiftSet, hBm] using heq
        exact absurd (heq' ▸ hB) hsA
    · have heq' : A = shiftSet i j B := by simpa [shiftSet, hAm] using heq
      exact absurd (heq'.symm ▸ hA) hsB

private lemma shiftOp_card {n : ℕ} {i j : Fin n} (hij : i ≠ j) (H : Family n) :
    (shiftOp i j H).card = H.card :=
  Finset.card_image_of_injOn (shiftOp_injOn hij H)

private lemma shiftOp_weight_lt {n : ℕ} {i j : Fin n} (hij : i < j) {H : Family n}
    {A0 : Finset (Fin n)} (hA0 : A0 ∈ H) (hi0 : i ∈ A0) (hj0 : j ∉ A0)
    (hnot : insert j (A0.erase i) ∉ H) :
    shiftWeight H < shiftWeight (shiftOp i j H) := by
  unfold shiftWeight shiftOp
  rw [Finset.sum_image (shiftOp_injOn (ne_of_lt hij) H)]
  refine Finset.sum_lt_sum ?_ ?_
  · intro A hA
    split_ifs with hsA
    · exact le_rfl
    · by_cases hAm : i ∈ A ∧ j ∉ A
      · exact le_of_lt (shiftSet_weight_lt hij hAm.1 hAm.2)
      · exact absurd (by simpa [shiftSet, hAm] using hA : shiftSet i j A ∈ H) hsA
  · refine ⟨A0, hA0, ?_⟩
    have hs0 : shiftSet i j A0 = insert j (A0.erase i) := by simp [shiftSet, hi0, hj0]
    simp only [hs0, hnot, ite_false]
    rw [← hs0]
    exact shiftSet_weight_lt hij hi0 hj0

private lemma shiftOp_mem_iff {n : ℕ} {i j : Fin n} (hij : i ≠ j) {H : Family n}
    {B : Finset (Fin n)} :
    B ∈ shiftOp i j H ↔
      (B ∈ H ∧ shiftSet i j B ∈ H) ∨
      (j ∈ B ∧ i ∉ B ∧ insert i (B.erase j) ∈ H) := by
  unfold shiftOp
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨A, hA, hEq⟩
    split_ifs at hEq with hsA
    · subst hEq; exact Or.inl ⟨hA, hsA⟩
    · by_cases hAm : i ∈ A ∧ j ∉ A
      · have hB_eq : B = insert j (A.erase i) := by
          simp only [shiftSet, hAm] at hEq
          exact hEq.symm
        subst hB_eq
        refine Or.inr ⟨Finset.mem_insert_self j _, by simp [hij], ?_⟩
        have : insert i ((insert j (A.erase i)).erase j) = A := by
          ext x
          by_cases hxi : x = i
          · subst hxi; simp [hAm.1, hij]
          · by_cases hxj : x = j
            · subst hxj; simp [hAm.2, hij.symm]
            · simp [hxi, hxj]
        rw [this]; exact hA
      · simp only [shiftSet, hAm, ite_false] at hEq
        exact absurd (by simpa [shiftSet, hAm] using hA : shiftSet i j A ∈ H) hsA
  · rintro (⟨hB, hsB⟩ | ⟨hjB, hiB, hpre⟩)
    · exact ⟨B, hB, by simp [hsB]⟩
    · by_cases hBH : B ∈ H
      · refine ⟨B, hBH, ?_⟩
        have hsB : shiftSet i j B = B := by simp [shiftSet, hiB]
        simp [hsB, hBH]
      · refine ⟨insert i (B.erase j), hpre, ?_⟩
        have hsm : shiftSet i j (insert i (B.erase j)) = B := by
          have hi' : i ∈ insert i (B.erase j) := Finset.mem_insert_self i _
          have hj' : j ∉ insert i (B.erase j) := by simp [hij.symm]
          simp only [shiftSet, hi', hj', not_false_eq_true, and_self, ite_true]
          ext x
          by_cases hxi : x = i
          · subst hxi; simp [hiB, hij]
          · by_cases hxj : x = j
            · subst hxj; simp [hjB, hij.symm]
            · simp [hxi, hxj]
        simp [hsm, hBH]

private lemma shiftOp_mem_of_not_i {n : ℕ} {i j : Fin n} (hij : i ≠ j) {H : Family n}
    {B : Finset (Fin n)} (hB : B ∈ H) (hiB : i ∉ B) : B ∈ shiftOp i j H :=
  (shiftOp_mem_iff hij).mpr (Or.inl ⟨hB, by simp [shiftSet, hiB, hB]⟩)

private lemma shiftOp_mem_of_j {n : ℕ} {i j : Fin n} (hij : i ≠ j) {H : Family n}
    {B : Finset (Fin n)} (hB : B ∈ H) (hjB : j ∈ B) : B ∈ shiftOp i j H :=
  (shiftOp_mem_iff hij).mpr (Or.inl ⟨hB, by simp [shiftSet, hjB, hB]⟩)

private lemma shiftOp_mem_of_move {n : ℕ} {i j : Fin n} (hij : i ≠ j) {H : Family n}
    {A : Finset (Fin n)} (hA : A ∈ H) (hiA : i ∈ A) (hjA : j ∉ A) :
    insert j (A.erase i) ∈ shiftOp i j H := by
  refine (shiftOp_mem_iff hij).mpr (Or.inr ⟨Finset.mem_insert_self j _, by simp [hij], ?_⟩)
  have : insert i ((insert j (A.erase i)).erase j) = A := by
    ext x
    by_cases hxi : x = i
    · subst hxi; simp [hiA, hij]
    · by_cases hxj : x = j
      · subst hxj; simp [hjA, hij.symm]
      · simp [hxi, hxj]
  rw [this]; exact hA

private lemma mem_or_pre_of_mem_shiftOp {n : ℕ} {i j : Fin n} (hij : i ≠ j) {H : Family n}
    {B : Finset (Fin n)} (hB : B ∈ shiftOp i j H) :
    B ∈ H ∨ (j ∈ B ∧ i ∉ B ∧ insert i (B.erase j) ∈ H) := by
  rcases (shiftOp_mem_iff hij).mp hB with ⟨h, _⟩ | h
  · exact Or.inl h
  · exact Or.inr h

private lemma both_mem_of_i_mem_shiftOp {n : ℕ} {i j : Fin n} (hij : i ≠ j) {H : Family n}
    {B : Finset (Fin n)} (hB : B ∈ shiftOp i j H) (hiB : i ∈ B) (hjB : j ∉ B) :
    B ∈ H ∧ insert j (B.erase i) ∈ H := by
  rcases (shiftOp_mem_iff hij).mp hB with ⟨h1, h2⟩ | ⟨_, hni, _⟩
  · exact ⟨h1, by simpa [shiftSet, hiB, hjB] using h2⟩
  · exact absurd hiB hni

private lemma shiftOp_isDownSet {n : ℕ} {i j : Fin n} (hij : i ≠ j) {H : Family n}
    (hd : IsDownSet H) : IsDownSet (shiftOp i j H) := by
  intro A hA B hBA
  by_cases hiB : i ∈ B
  · by_cases hjB : j ∈ B
    · rcases mem_or_pre_of_mem_shiftOp hij hA with hAH | ⟨_, hni, _⟩
      · exact shiftOp_mem_of_j hij (hd A hAH B hBA) hjB
      · exact absurd (hBA hiB) hni
    · by_cases hjA : j ∈ A
      · rcases mem_or_pre_of_mem_shiftOp hij hA with hAH | ⟨_, hni, _⟩
        · have hB1 : B ∈ H := hd A hAH B hBA
          have hB2 : insert j (B.erase i) ∈ H := by
            refine hd A hAH (insert j (B.erase i)) ?_
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_erase] at hx
            rcases hx with rfl | ⟨_, hxB⟩
            · exact hjA
            · exact hBA hxB
          exact (shiftOp_mem_iff hij).mpr (Or.inl ⟨hB1, by simp [shiftSet, hiB, hjB, hB2]⟩)
        · exact absurd (hBA hiB) hni
      · obtain ⟨hAH, hAs⟩ := both_mem_of_i_mem_shiftOp hij hA (hBA hiB) hjA
        have hB1 : B ∈ H := hd A hAH B hBA
        have hB2 : insert j (B.erase i) ∈ H := by
          refine hd (insert j (A.erase i)) hAs (insert j (B.erase i)) ?_
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_erase] at hx ⊢
          rcases hx with rfl | ⟨hxi, hxB⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hxi, hBA hxB⟩
        exact (shiftOp_mem_iff hij).mpr (Or.inl ⟨hB1, by simp [shiftSet, hiB, hjB, hB2]⟩)
  · by_cases hjB : j ∈ B
    · rcases mem_or_pre_of_mem_shiftOp hij hA with hAH | ⟨_, _, hpre⟩
      · exact shiftOp_mem_of_j hij (hd A hAH B hBA) hjB
      · have hsub : insert i (B.erase j) ⊆ insert i (A.erase j) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_erase] at hx ⊢
          rcases hx with rfl | ⟨hxj, hxB⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hxj, hBA hxB⟩
        exact (shiftOp_mem_iff hij).mpr (Or.inr ⟨hjB, hiB, hd _ hpre _ hsub⟩)
    · rcases mem_or_pre_of_mem_shiftOp hij hA with hAH | ⟨_, _, hpre⟩
      · exact shiftOp_mem_of_not_i hij (hd A hAH B hBA) hiB
      · have hsub : B ⊆ insert i (A.erase j) := by
          intro x hx
          refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, hBA hx⟩)
          intro hxj; subst hxj; exact hjB hx
        exact shiftOp_mem_of_not_i hij (hd _ hpre B hsub) hiB

private lemma shiftOp_covering {n : ℕ} {i j : Fin n} (hij : i ≠ j) {H : Family n}
    (hd : IsDownSet H) (hc : covering H) : covering (shiftOp i j H) := by
  intro x
  refine ⟨{x}, ?_, Finset.mem_singleton_self x⟩
  by_cases hxi : x = i
  · subst hxi
    refine (shiftOp_mem_iff hij).mpr (Or.inl ⟨singleton_mem_of_covering hd hc x, ?_⟩)
    have hsi : shiftSet x j {x} = {j} := by simp [shiftSet, Ne.symm hij]
    rw [hsi]
    exact singleton_mem_of_covering hd hc j
  · exact shiftOp_mem_of_not_i hij (singleton_mem_of_covering hd hc x) (by simp [Ne.symm hxi])

private lemma shiftOp_cross_union {n r : ℕ} {i j : Fin n} (hij : i ≠ j)
    (H : Fin r → Family n)
    (hcu : ∀ g : Fin r → Finset (Fin n), (∀ k, g k ∈ H k) → Finset.univ.biUnion g ≠ Finset.univ) :
    ∀ f : Fin r → Finset (Fin n), (∀ k, f k ∈ shiftOp i j (H k)) →
      Finset.univ.biUnion f ≠ Finset.univ := by
  classical
  intro f hf heq
  have hi_ex : ∃ k, i ∈ f k := by
    have : i ∈ Finset.univ.biUnion f := heq ▸ Finset.mem_univ i
    rcases Finset.mem_biUnion.mp this with ⟨k, _, hk⟩
    exact ⟨k, hk⟩
  have hj_ex : ∃ k, j ∈ f k := by
    have : j ∈ Finset.univ.biUnion f := heq ▸ Finset.mem_univ j
    rcases Finset.mem_biUnion.mp this with ⟨k, _, hk⟩
    exact ⟨k, hk⟩
  by_cases hboth_ex : ∃ k, i ∈ f k ∧ j ∈ f k
  · rcases hboth_ex with ⟨k0, hik0, hjk0⟩
    have hpre : ∀ k, ∃ g, g ∈ H k ∧ ∀ x, x ≠ i → x ≠ j → x ∈ f k → x ∈ g := by
      intro k
      rcases mem_or_pre_of_mem_shiftOp hij (hf k) with h | ⟨_, _, hp⟩
      · exact ⟨f k, h, fun _ _ _ hx => hx⟩
      · exact ⟨insert i ((f k).erase j), hp, fun x _ hxj hx =>
          Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxj, hx⟩)⟩
    choose g hgH hgkeep using hpre
    have hk0H : f k0 ∈ H k0 := by
      rcases mem_or_pre_of_mem_shiftOp hij (hf k0) with h | ⟨_, hni, _⟩
      · exact h
      · exact absurd hik0 hni
    let g' : Fin r → Finset (Fin n) := fun k => if k = k0 then f k0 else g k
    have hg'H : ∀ k, g' k ∈ H k := by
      intro k; dsimp [g']; split_ifs with h
      · subst h; exact hk0H
      · exact hgH k
    apply hcu g' hg'H
    apply Finset.Subset.antisymm (Finset.subset_univ _)
    intro x _
    by_cases hxi : x = i
    · subst hxi; exact Finset.mem_biUnion.mpr ⟨k0, Finset.mem_univ _, by simp [g', hik0]⟩
    · by_cases hxj : x = j
      · subst hxj; exact Finset.mem_biUnion.mpr ⟨k0, Finset.mem_univ _, by simp [g', hjk0]⟩
      · have hxU : x ∈ Finset.univ.biUnion f := heq ▸ Finset.mem_univ x
        rcases Finset.mem_biUnion.mp hxU with ⟨k, _, hxk⟩
        refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, ?_⟩
        dsimp [g']; split_ifs with hk
        · subst hk; exact hxk
        · exact hgkeep k x hxi hxj hxk
  · by_cases hmoved : ∃ k, f k ∉ H k
    · rcases hi_ex with ⟨ki, hiki⟩
      have hnotj : j ∉ f ki := fun hjk => hboth_ex ⟨ki, hiki, hjk⟩
      obtain ⟨hkiH, hkiS⟩ := both_mem_of_i_mem_shiftOp hij (hf ki) hiki hnotj
      rcases hmoved with ⟨km, hkm⟩
      have hkm_pre : j ∈ f km ∧ i ∉ f km ∧ insert i ((f km).erase j) ∈ H km := by
        rcases mem_or_pre_of_mem_shiftOp hij (hf km) with h | hp
        · exact absurd h hkm
        · exact hp
      have hkm_ne : km ≠ ki := fun h => hkm (h ▸ hkiH)
      have hpre : ∀ k, ∃ g, g ∈ H k ∧ ∀ x, x ≠ i → x ≠ j → x ∈ f k → x ∈ g := by
        intro k
        rcases mem_or_pre_of_mem_shiftOp hij (hf k) with h | ⟨_, _, hp⟩
        · exact ⟨f k, h, fun _ _ _ hx => hx⟩
        · exact ⟨insert i ((f k).erase j), hp, fun x _ hxj hx =>
            Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxj, hx⟩)⟩
      choose g hgH hgkeep using hpre
      let g' : Fin r → Finset (Fin n) := fun k =>
        if k = ki then insert j ((f ki).erase i)
        else if k = km then insert i ((f km).erase j)
        else g k
      have hg'H : ∀ k, g' k ∈ H k := by
        intro k; dsimp [g']; split_ifs with h1 h2
        · subst h1; exact hkiS
        · subst h2; exact hkm_pre.2.2
        · exact hgH k
      apply hcu g' hg'H
      apply Finset.Subset.antisymm (Finset.subset_univ _)
      intro x _
      by_cases hxi : x = i
      · subst hxi
        refine Finset.mem_biUnion.mpr ⟨km, Finset.mem_univ _, ?_⟩
        simp [g', hkm_ne]
      · by_cases hxj : x = j
        · subst hxj
          refine Finset.mem_biUnion.mpr ⟨ki, Finset.mem_univ _, ?_⟩
          simp [g']
        · have hxU : x ∈ Finset.univ.biUnion f := heq ▸ Finset.mem_univ x
          rcases Finset.mem_biUnion.mp hxU with ⟨k, _, hxk⟩
          refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, ?_⟩
          dsimp [g']; split_ifs with h1 h2
          · subst h1; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxi, hxk⟩)
          · subst h2; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxj, hxk⟩)
          · exact hgkeep k x hxi hxj hxk
    · push Not at hmoved
      exact hcu f hmoved heq

private lemma shiftOp_unionDeficit {n r : ℕ} {i j : Fin n} (hij : i ≠ j) {H : Family n}
    (hu : unionDeficitAtLeast H r 1) : unionDeficitAtLeast (shiftOp i j H) r 1 := by
  intro f hf
  have hcu : ∀ g : Fin r → Finset (Fin n), (∀ k, g k ∈ H) → Finset.univ.biUnion g ≠ Finset.univ := by
    intro g hg heq
    have hdef := hu g hg
    rw [heq, Finset.card_univ, Fintype.card_fin] at hdef
    omega
  have hne := shiftOp_cross_union hij (fun _ => H) hcu f hf
  have hlt : (Finset.univ.biUnion f).card < (Finset.univ : Finset (Fin n)).card :=
    Finset.card_lt_card (lt_of_le_of_ne (Finset.subset_univ _) hne)
  rw [Finset.card_univ, Fintype.card_fin] at hlt
  omega

private lemma exists_shifted_or_last_shift {n r : ℕ}
    (H : Family n) (hd : IsDownSet H) (hc : covering H)
    (hu : unionDeficitAtLeast H r 1) (hh : noHole H (r + 1)) :
    ∃ H' : Family n, H'.card = H.card ∧ IsDownSet H' ∧ covering H' ∧
      unionDeficitAtLeast H' r 1 ∧ noHole H' (r + 1) ∧
      (IsShifted H' ∨ ∃ i j : Fin n, i < j ∧ ∃ Z : Finset (Fin n), Z.card = r + 1 ∧
        shiftOp i j H' ⊆ braceDaykin Z) := by
  classical
  let maxW := H.card * (n * n)
  have hstep : ∀ d : ℕ, ∀ K : Family n,
      K.card = H.card → IsDownSet K → covering K →
      unionDeficitAtLeast K r 1 → noHole K (r + 1) →
      maxW - shiftWeight K ≤ d →
      ∃ H' : Family n, H'.card = H.card ∧ IsDownSet H' ∧ covering H' ∧
        unionDeficitAtLeast H' r 1 ∧ noHole H' (r + 1) ∧
        (IsShifted H' ∨ ∃ i j : Fin n, i < j ∧ ∃ Z : Finset (Fin n), Z.card = r + 1 ∧
          shiftOp i j H' ⊆ braceDaykin Z) := by
    intro d
    induction d with
    | zero =>
      intro K hKc hKd hKcov hKu hKh hdw
      by_cases hsh : IsShifted K
      · exact ⟨K, hKc, hKd, hKcov, hKu, hKh, Or.inl hsh⟩
      · unfold IsShifted at hsh
        push Not at hsh
        rcases hsh with ⟨i, j, hij, A, hA, hiA, hjA, hnot⟩
        let K' := shiftOp i j K
        have hw_lt : shiftWeight K < shiftWeight K' := shiftOp_weight_lt hij hA hiA hjA hnot
        have hw_le : shiftWeight K' ≤ maxW := by
          unfold shiftWeight
          have hcard' : K'.card = H.card := by rw [shiftOp_card (ne_of_lt hij), hKc]
          calc ∑ B ∈ K', ∑ x ∈ B, x.val
              ≤ ∑ _B ∈ K', n * n := by
                refine Finset.sum_le_sum fun B _ => ?_
                calc ∑ x ∈ B, x.val ≤ ∑ _x ∈ B, n := Finset.sum_le_sum fun x _ => le_of_lt x.isLt
                  _ = B.card * n := by rw [Finset.sum_const, smul_eq_mul]
                  _ ≤ n * n := Nat.mul_le_mul_right n (by
                      have := Finset.card_le_univ B; simpa using this)
            _ = K'.card * (n * n) := by rw [Finset.sum_const, smul_eq_mul]
            _ = maxW := by rw [hcard']
        omega
    | succ d ih =>
      intro K hKc hKd hKcov hKu hKh hdw
      by_cases hsh : IsShifted K
      · exact ⟨K, hKc, hKd, hKcov, hKu, hKh, Or.inl hsh⟩
      · unfold IsShifted at hsh
        push Not at hsh
        rcases hsh with ⟨i, j, hij, A, hA, hiA, hjA, hnot⟩
        let K' := shiftOp i j K
        by_cases hKh' : noHole K' (r + 1)
        · have hw_lt : shiftWeight K < shiftWeight K' := shiftOp_weight_lt hij hA hiA hjA hnot
          have hcard' : K'.card = H.card := by rw [shiftOp_card (ne_of_lt hij), hKc]
          exact ih K' hcard'
            (shiftOp_isDownSet (ne_of_lt hij) hKd)
            (shiftOp_covering (ne_of_lt hij) hKd hKcov)
            (shiftOp_unionDeficit (ne_of_lt hij) hKu)
            hKh' (by omega)
        · unfold noHole at hKh'
          push Not at hKh'
          rcases hKh' with ⟨Z, hZ, hsub⟩
          exact ⟨K, hKc, hKd, hKcov, hKu, hKh, Or.inr ⟨i, j, hij, Z, hZ, hsub⟩⟩
  exact hstep maxW H rfl hd hc hu hh (Nat.sub_le maxW (shiftWeight H))

private lemma shiftOp_weight_le {n : ℕ} {i j : Fin n} (hij : i < j) (H : Family n) :
    shiftWeight H ≤ shiftWeight (shiftOp i j H) := by
  unfold shiftWeight shiftOp
  rw [Finset.sum_image (shiftOp_injOn (ne_of_lt hij) H)]
  refine Finset.sum_le_sum fun B hB => ?_
  split_ifs with hsB
  · exact le_rfl
  · by_cases hBm : i ∈ B ∧ j ∉ B
    · exact le_of_lt (shiftSet_weight_lt hij hBm.1 hBm.2)
    · exact absurd (by simpa [shiftSet, hBm] using hB : shiftSet i j B ∈ H) hsB

private lemma exists_sim_shifted {y r : ℕ} (h0pos : 0 < r) (G : Fin r → Family y)
    (hd : ∀ k, IsDownSet (G k))
    (hne : ∀ k, (G k).Nonempty)
    (hc : covering (G ⟨0, h0pos⟩))
    (hcu : ∀ f : Fin r → Finset (Fin y), (∀ k, f k ∈ G k) → Finset.univ.biUnion f ≠ Finset.univ) :
    ∃ G' : Fin r → Family y,
      (∀ k, (G' k).card = (G k).card) ∧
      (∀ k, IsDownSet (G' k)) ∧
      (∀ k, (G' k).Nonempty) ∧
      covering (G' ⟨0, h0pos⟩) ∧
      (∀ f : Fin r → Finset (Fin y), (∀ k, f k ∈ G' k) → Finset.univ.biUnion f ≠ Finset.univ) ∧
      (∀ k, IsShifted (G' k)) := by
  classical
  let maxW := ∑ k : Fin r, (G k).card * (y * y)
  have hstep : ∀ d : ℕ, ∀ K : Fin r → Family y,
      (∀ k, (K k).card = (G k).card) →
      (∀ k, IsDownSet (K k)) →
      (∀ k, (K k).Nonempty) →
      covering (K ⟨0, h0pos⟩) →
      (∀ f : Fin r → Finset (Fin y), (∀ k, f k ∈ K k) → Finset.univ.biUnion f ≠ Finset.univ) →
      maxW - ∑ k : Fin r, shiftWeight (K k) ≤ d →
      ∃ G' : Fin r → Family y,
        (∀ k, (G' k).card = (G k).card) ∧
        (∀ k, IsDownSet (G' k)) ∧
        (∀ k, (G' k).Nonempty) ∧
        covering (G' ⟨0, h0pos⟩) ∧
        (∀ f : Fin r → Finset (Fin y), (∀ k, f k ∈ G' k) → Finset.univ.biUnion f ≠ Finset.univ) ∧
        (∀ k, IsShifted (G' k)) := by
    intro d
    induction d with
    | zero =>
      intro K hKc hKd hKne hKcov hKcu hdw
      by_cases hsh : ∀ k, IsShifted (K k)
      · exact ⟨K, hKc, hKd, hKne, hKcov, hKcu, hsh⟩
      · push Not at hsh
        rcases hsh with ⟨k0, hnk0⟩
        unfold IsShifted at hnk0
        push Not at hnk0
        rcases hnk0 with ⟨i, j, hij, A, hA, hiA, hjA, hnot⟩
        let K' : Fin r → Family y := fun k => shiftOp i j (K k)
        have hlt_k0 : shiftWeight (K k0) < shiftWeight (K' k0) :=
          shiftOp_weight_lt hij hA hiA hjA hnot
        have hle_all : ∀ k, shiftWeight (K k) ≤ shiftWeight (K' k) :=
          fun k => shiftOp_weight_le hij (K k)
        have hw_lt : ∑ k : Fin r, shiftWeight (K k) < ∑ k : Fin r, shiftWeight (K' k) :=
          Finset.sum_lt_sum (fun k _ => hle_all k) ⟨k0, Finset.mem_univ k0, hlt_k0⟩
        have hw_le : ∑ k : Fin r, shiftWeight (K' k) ≤ maxW := by
          refine Finset.sum_le_sum fun k _ => ?_
          unfold shiftWeight
          have hcard' : (K' k).card = (G k).card := by
            rw [shiftOp_card (ne_of_lt hij), hKc k]
          calc ∑ B ∈ K' k, ∑ x ∈ B, x.val
              ≤ ∑ _B ∈ K' k, y * y := by
                refine Finset.sum_le_sum fun B _ => ?_
                calc ∑ x ∈ B, x.val ≤ ∑ _x ∈ B, y := Finset.sum_le_sum fun x _ => le_of_lt x.isLt
                  _ = B.card * y := by rw [Finset.sum_const, smul_eq_mul]
                  _ ≤ y * y := Nat.mul_le_mul_right y (by
                      have := Finset.card_le_univ B; simpa using this)
            _ = (K' k).card * (y * y) := by rw [Finset.sum_const, smul_eq_mul]
            _ = (G k).card * (y * y) := by rw [hcard']
        omega
    | succ d ih =>
      intro K hKc hKd hKne hKcov hKcu hdw
      by_cases hsh : ∀ k, IsShifted (K k)
      · exact ⟨K, hKc, hKd, hKne, hKcov, hKcu, hsh⟩
      · push Not at hsh
        rcases hsh with ⟨k0, hnk0⟩
        unfold IsShifted at hnk0
        push Not at hnk0
        rcases hnk0 with ⟨i, j, hij, A, hA, hiA, hjA, hnot⟩
        let K' : Fin r → Family y := fun k => shiftOp i j (K k)
        have hlt_k0 : shiftWeight (K k0) < shiftWeight (K' k0) :=
          shiftOp_weight_lt hij hA hiA hjA hnot
        have hle_all : ∀ k, shiftWeight (K k) ≤ shiftWeight (K' k) :=
          fun k => shiftOp_weight_le hij (K k)
        have hw_lt : ∑ k : Fin r, shiftWeight (K k) < ∑ k : Fin r, shiftWeight (K' k) :=
          Finset.sum_lt_sum (fun k _ => hle_all k) ⟨k0, Finset.mem_univ k0, hlt_k0⟩
        have hK'c : ∀ k, (K' k).card = (G k).card :=
          fun k => by rw [shiftOp_card (ne_of_lt hij), hKc k]
        have hK'ne : ∀ k, (K' k).Nonempty := by
          intro k
          rw [← Finset.card_pos, shiftOp_card (ne_of_lt hij), Finset.card_pos]
          exact hKne k
        exact ih K' hK'c
          (fun k => shiftOp_isDownSet (ne_of_lt hij) (hKd k))
          hK'ne
          (shiftOp_covering (ne_of_lt hij) (hKd ⟨0, h0pos⟩) hKcov)
          (shiftOp_cross_union (ne_of_lt hij) K hKcu)
          (by omega)
  exact hstep maxW G (fun _ => rfl) hd hne hc hcu (Nat.sub_le _ _)

private lemma last_shift_mem_and_not_mem {n r : ℕ} {H : Family n}
    (hh : noHole H (r + 1)) {i j : Fin n} (hij : i ≠ j) {Z : Finset (Fin n)}
    (hZ : Z.card = r + 1) (hsub : shiftOp i j H ⊆ braceDaykin Z) :
    i ∈ Z ∧ j ∉ Z := by
  have hnot_i : i ∉ Z → False := by
    intro hiZ
    apply hh Z hZ
    intro A hA
    by_cases hAm : i ∈ A ∧ j ∉ A
    · by_cases hs : shiftSet i j A ∈ H
      · exact hsub ((shiftOp_mem_iff hij).mpr (Or.inl ⟨hA, hs⟩))
      · have hsm : insert j (A.erase i) ∈ shiftOp i j H :=
          shiftOp_mem_of_move hij hA hAm.1 hAm.2
        have hbd := mem_braceDaykin.mp (hsub hsm)
        have hsubI : A ∩ Z ⊆ insert j (A.erase i) ∩ Z := by
          intro x hx
          rcases Finset.mem_inter.mp hx with ⟨hxA, hxZ⟩
          have hxi : x ≠ i := fun h => hiZ (h ▸ hxZ)
          exact Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxi, hxA⟩), hxZ⟩
        have hle := Finset.card_le_card hsubI
        exact mem_braceDaykin.mpr (le_trans hle hbd)
    · have hs : shiftSet i j A ∈ H := by simpa [shiftSet, hAm] using hA
      exact hsub ((shiftOp_mem_iff hij).mpr (Or.inl ⟨hA, hs⟩))
  have hnot_j : j ∈ Z → False := by
    intro hjZ
    apply hh Z hZ
    intro A hA
    by_cases hAm : i ∈ A ∧ j ∉ A
    · by_cases hs : shiftSet i j A ∈ H
      · exact hsub ((shiftOp_mem_iff hij).mpr (Or.inl ⟨hA, hs⟩))
      · have hsm : insert j (A.erase i) ∈ shiftOp i j H :=
          shiftOp_mem_of_move hij hA hAm.1 hAm.2
        have hbd := mem_braceDaykin.mp (hsub hsm)
        have hiZ : i ∈ Z := by_contra hnot_i
        have hcard_eq : (A ∩ Z).card = (insert j (A.erase i) ∩ Z).card := by
          have heq1 : insert j (A.erase i) ∩ Z = insert j ((A ∩ Z).erase i) := by
            ext x
            simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro ⟨rfl | ⟨hxi, hxA⟩, hxZ⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hxi, hxA, hxZ⟩
            · rintro (rfl | ⟨hxi, hxA, hxZ⟩)
              · exact ⟨Or.inl rfl, hjZ⟩
              · exact ⟨Or.inr ⟨hxi, hxA⟩, hxZ⟩
          rw [heq1, Finset.card_insert_of_notMem, Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hAm.1, hiZ⟩)]
          · have hpos : 0 < (A ∩ Z).card := Finset.card_pos.mpr ⟨i, Finset.mem_inter.mpr ⟨hAm.1, hiZ⟩⟩
            omega
          · intro hmem
            exact hAm.2 (Finset.mem_inter.mp (Finset.mem_of_mem_erase hmem)).1
        exact mem_braceDaykin.mpr (by omega)
    · have hs : shiftSet i j A ∈ H := by simpa [shiftSet, hAm] using hA
      exact hsub ((shiftOp_mem_iff hij).mpr (Or.inl ⟨hA, hs⟩))
  exact ⟨by_contra hnot_i, hnot_j⟩

private lemma case_A_sum_sym {M r : ℕ} {ι : Type*} [DecidableEq ι]
    (Z' P Q : Finset ι) (u v w : ι → ℕ)
    (hZ : Z'.card = r) (hPZ : P ⊆ Z') (hQZ : Q ⊆ Z') (hdisj : Disjoint P Q)
    (hPpos : 1 ≤ P.card) (hle : P.card ≤ Q.card)
    (huw : ∀ a ∈ P, u a ≤ w a) (hvw : ∀ b ∈ Q, v b ≤ w b) (hwM : ∀ z ∈ Z', w z ≤ M)
    (huv : ∀ a ∈ P, ∀ b ∈ Q, u a + v b ≤ M)
    (hww : ∀ z1 ∈ Z', ∀ z2 ∈ Z', z1 ≠ z2 →
      (∃ a ∈ P, ∃ b ∈ Q, a ≠ z1 ∧ a ≠ z2 ∧ b ≠ z1 ∧ b ≠ z2) → w z1 + w z2 ≤ M)
    (hvw_pair : ∀ b ∈ Q, ∀ z ∈ Z', z ≠ b → (∃ a ∈ P, a ≠ z) → v b + w z ≤ M) :
    (∑ a ∈ P, u a) + (∑ b ∈ Q, v b) + (∑ z ∈ Z', w z) ≤ (r + 2) * M := by
  let R := Z' \ (P ∪ Q)
  have hPQ_sub : P ∪ Q ⊆ Z' := Finset.union_subset hPZ hQZ
  have hPQ_card : (P ∪ Q).card = P.card + Q.card := Finset.card_union_of_disjoint hdisj
  have hR_card : R.card + P.card + Q.card = r := by
    have hs : R.card = Z'.card - (P ∪ Q).card := Finset.card_sdiff_of_subset hPQ_sub
    have hle_pq : (P ∪ Q).card ≤ Z'.card := Finset.card_le_card hPQ_sub
    omega
  have hsum_w : ∑ z ∈ Z', w z = (∑ a ∈ P, w a) + (∑ b ∈ Q, w b) + (∑ z ∈ R, w z) := by
    have hsplit : ∑ z ∈ Z', w z = ∑ z ∈ P ∪ Q, w z + ∑ z ∈ R, w z := by
      have hsd : ∑ z ∈ R, w z + ∑ z ∈ P ∪ Q, w z = ∑ z ∈ Z', w z := Finset.sum_sdiff hPQ_sub (f := w)
      omega
    rw [hsplit, Finset.sum_union hdisj]
  have hR_le : ∑ z ∈ R, w z ≤ R.card * M := by
    calc ∑ z ∈ R, w z ≤ ∑ _z ∈ R, M := Finset.sum_le_sum fun z hz => hwM z (Finset.mem_sdiff.mp hz).1
      _ = R.card * M := by rw [Finset.sum_const, smul_eq_mul]
  have hP_double : ∑ a ∈ P, u a + ∑ a ∈ P, w a ≤ 2 * ∑ a ∈ P, w a := by
    have : ∑ a ∈ P, u a ≤ ∑ a ∈ P, w a := Finset.sum_le_sum huw
    omega
  have hQ_double : ∑ b ∈ Q, v b + ∑ b ∈ Q, w b ≤ 2 * ∑ b ∈ Q, w b := by
    have : ∑ b ∈ Q, v b ≤ ∑ b ∈ Q, w b := Finset.sum_le_sum hvw
    omega
  have hQ_cyc : 3 ≤ Q.card → 2 * ∑ b ∈ Q, w b ≤ Q.card * M := by
    intro hQ3
    refine cyclic_pair_sum_bound Q w M (by omega) ?_
    intro b1 hb1 b2 hb2 hne
    have hrem : (Q \ {b1, b2}).Nonempty := by
      refine Finset.card_pos.mp ?_
      have hsub2 : ({b1, b2} : Finset ι) ⊆ Q := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hs := Finset.card_sdiff_of_subset hsub2
      rw [Finset.card_pair hne] at hs
      omega
    rcases hrem with ⟨b3, hb3⟩
    have hb3Q : b3 ∈ Q := (Finset.mem_sdiff.mp hb3).1
    have hb3_ne : b3 ≠ b1 ∧ b3 ≠ b2 := by
      have := (Finset.mem_sdiff.mp hb3).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this
      exact this
    rcases Finset.card_pos.mp (by omega : 0 < P.card) with ⟨a, haP⟩
    have ha_ne1 : a ≠ b1 := fun h => Finset.disjoint_left.mp hdisj haP (h ▸ hb1)
    have ha_ne2 : a ≠ b2 := fun h => Finset.disjoint_left.mp hdisj haP (h ▸ hb2)
    exact hww b1 (hQZ hb1) b2 (hQZ hb2) hne ⟨a, haP, b3, hb3Q, ha_ne1, ha_ne2, hb3_ne.1, hb3_ne.2⟩
  rw [hsum_w]
  by_cases hP1 : P.card = 1
  · rcases Finset.card_eq_one.mp hP1 with ⟨a, hPeq⟩
    have haP : a ∈ P := by rw [hPeq]; exact Finset.mem_singleton_self a
    have huP : ∑ x ∈ P, u x = u a := by rw [hPeq, Finset.sum_singleton]
    have hwP : ∑ x ∈ P, w x = w a := by rw [hPeq, Finset.sum_singleton]
    by_cases hQ1 : Q.card = 1
    · rcases Finset.card_eq_one.mp hQ1 with ⟨b, hQeq⟩
      have hbQ : b ∈ Q := by rw [hQeq]; exact Finset.mem_singleton_self b
      have hvQ : ∑ x ∈ Q, v x = v b := by rw [hQeq, Finset.sum_singleton]
      have hwQ : ∑ x ∈ Q, w x = w b := by rw [hQeq, Finset.sum_singleton]
      have h1 := huv a haP b hbQ
      have h2 := hwM a (hPZ haP)
      have h3 := hwM b (hQZ hbQ)
      rw [huP, hwP, hvQ, hwQ]
      have htot : R.card * M + 3 * M ≤ (r + 2) * M := by
        rw [← Nat.add_mul]; exact Nat.mul_le_mul_right M (by omega)
      omega
    · by_cases hQ2 : Q.card = 2
      · rcases Finset.card_eq_two.mp hQ2 with ⟨b1, b2, h12, hQeq⟩
        have hb1Q : b1 ∈ Q := by rw [hQeq]; simp
        have hb2Q : b2 ∈ Q := by rw [hQeq]; simp
        have hvQ : ∑ x ∈ Q, v x = v b1 + v b2 := by rw [hQeq, Finset.sum_pair h12]
        have hwQ : ∑ x ∈ Q, w x = w b1 + w b2 := by rw [hQeq, Finset.sum_pair h12]
        have hab1 := huv a haP b1 hb1Q
        have hvb2w1 := hvw_pair b2 hb2Q b1 (hQZ hb1Q) h12
          ⟨a, haP, fun h => Finset.disjoint_left.mp hdisj haP (h ▸ hb1Q)⟩
        have hwa := hwM a (hPZ haP)
        have hwb2 := hwM b2 (hQZ hb2Q)
        rw [huP, hwP, hvQ, hwQ]
        have htot : R.card * M + 4 * M ≤ (r + 2) * M := by
          rw [← Nat.add_mul]; exact Nat.mul_le_mul_right M (by omega)
        omega
      · have hQ3 : 3 ≤ Q.card := by omega
        have hcQ := hQ_cyc hQ3
        have hwa := hwM a (hPZ haP)
        have hua := le_trans (huw a haP) hwa
        rw [huP, hwP]
        have htot : 2 * M + Q.card * M + R.card * M ≤ (r + 2) * M := by
          rw [← Nat.add_mul, ← Nat.add_mul]; exact Nat.mul_le_mul_right M (by omega)
        omega
  · by_cases hP2 : P.card = 2
    · by_cases hQ2 : Q.card = 2
      · rcases Finset.card_eq_two.mp hP2 with ⟨a1, a2, ha12, hPeq⟩
        rcases Finset.card_eq_two.mp hQ2 with ⟨b1, b2, hb12, hQeq⟩
        have ha1P : a1 ∈ P := by rw [hPeq]; simp
        have ha2P : a2 ∈ P := by rw [hPeq]; simp
        have hb1Q : b1 ∈ Q := by rw [hQeq]; simp
        have hb2Q : b2 ∈ Q := by rw [hQeq]; simp
        have hw1 : w a1 + w b1 ≤ M :=
          hww a1 (hPZ ha1P) b1 (hQZ hb1Q)
            (fun h => Finset.disjoint_left.mp hdisj ha1P (h ▸ hb1Q))
            ⟨a2, ha2P, b2, hb2Q, ha12.symm,
              fun h => Finset.disjoint_left.mp hdisj ha2P (h ▸ hb1Q),
              fun h => Finset.disjoint_left.mp hdisj ha1P (h ▸ hb2Q), hb12.symm⟩
        have hw2 : w a2 + w b2 ≤ M :=
          hww a2 (hPZ ha2P) b2 (hQZ hb2Q)
            (fun h => Finset.disjoint_left.mp hdisj ha2P (h ▸ hb2Q))
            ⟨a1, ha1P, b1, hb1Q, ha12,
              fun h => Finset.disjoint_left.mp hdisj ha1P (h ▸ hb2Q),
              fun h => Finset.disjoint_left.mp hdisj ha2P (h ▸ hb1Q), hb12⟩
        have hwaP : ∑ x ∈ P, w x = w a1 + w a2 := by rw [hPeq, Finset.sum_pair ha12]
        have hwbQ : ∑ x ∈ Q, w x = w b1 + w b2 := by rw [hQeq, Finset.sum_pair hb12]
        have htot : 4 * M + R.card * M ≤ (r + 2) * M := by
          rw [← Nat.add_mul]; exact Nat.mul_le_mul_right M (by omega)
        omega
      · have hQ3 : 3 ≤ Q.card := by omega
        have hcQ := hQ_cyc hQ3
        have hP_le : ∑ a ∈ P, w a ≤ 2 * M := by
          calc ∑ a ∈ P, w a ≤ ∑ _a ∈ P, M := Finset.sum_le_sum fun a ha => hwM a (hPZ ha)
            _ = P.card * M := by rw [Finset.sum_const, smul_eq_mul]
            _ = 2 * M := by rw [hP2]
        have htot : 4 * M + Q.card * M + R.card * M ≤ (r + 2) * M := by
          rw [← Nat.add_mul, ← Nat.add_mul]; exact Nat.mul_le_mul_right M (by omega)
        omega
    · have hP3 : 3 ≤ P.card := by omega
      have hQ3 : 3 ≤ Q.card := by omega
      have hcQ := hQ_cyc hQ3
      have hcP : 2 * ∑ a ∈ P, w a ≤ P.card * M := by
        refine cyclic_pair_sum_bound P w M (by omega) ?_
        intro a1 ha1 a2 ha2 hne
        have hrem : (P \ {a1, a2}).Nonempty := by
          refine Finset.card_pos.mp ?_
          have hsub2 : ({a1, a2} : Finset ι) ⊆ P := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have hs := Finset.card_sdiff_of_subset hsub2
          rw [Finset.card_pair hne] at hs
          omega
        rcases hrem with ⟨a3, ha3⟩
        have ha3P : a3 ∈ P := (Finset.mem_sdiff.mp ha3).1
        have ha3_ne : a3 ≠ a1 ∧ a3 ≠ a2 := by
          have := (Finset.mem_sdiff.mp ha3).2
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this
          exact this
        rcases Finset.card_pos.mp (by omega : 0 < Q.card) with ⟨b, hbQ⟩
        have hb_ne1 : b ≠ a1 := fun h => Finset.disjoint_left.mp hdisj ha1 (h ▸ hbQ)
        have hb_ne2 : b ≠ a2 := fun h => Finset.disjoint_left.mp hdisj ha2 (h ▸ hbQ)
        exact hww a1 (hPZ ha1) a2 (hPZ ha2) hne ⟨a3, ha3P, b, hbQ, ha3_ne.1, ha3_ne.2, hb_ne1, hb_ne2⟩
      have htot : P.card * M + Q.card * M + R.card * M ≤ (r + 2) * M := by
        rw [← Nat.add_mul, ← Nat.add_mul]; exact Nat.mul_le_mul_right M (by omega)
      omega

private lemma case_A_bound {n r : ℕ} (hr : 3 ≤ r) (hn : r + 2 ≤ n) {H : Family n}
    (hd : IsDownSet H) (hc : covering H) (hu : unionDeficitAtLeast H r 1)
    (hh : noHole H (r + 1)) {i j : Fin n} (hij : i < j) {Z : Finset (Fin n)}
    (hZ : Z.card = r + 1) (hsub : shiftOp i j H ⊆ braceDaykin Z) :
    2 ^ (r + 2) * H.card ≤ (r + 6) * 2 ^ n := by
  classical
  have hij_ne : i ≠ j := ne_of_lt hij
  obtain ⟨hiZ, hjZ⟩ := last_shift_mem_and_not_mem hh hij_ne hZ hsub
  let Z' : Finset (Fin n) := Z.erase i
  have hZ'_card : Z'.card = r := by rw [Finset.card_erase_of_mem hiZ, hZ]; omega
  have hiZ' : i ∉ Z' := Finset.notMem_erase i Z
  have hjZ' : j ∉ Z' := fun h => hjZ (Finset.mem_of_mem_erase h)
  let T : Finset (Fin n) := insert j (insert i Z')
  have hT_card : T.card = r + 2 := by
    rw [Finset.card_insert_of_notMem (by simp [hij_ne.symm, hjZ']),
        Finset.card_insert_of_notMem hiZ', hZ'_card]
  let Y : Finset (Fin n) := Finset.univ \ T
  have hY_card : Y.card = n - (r + 2) := by
    have := Finset.card_sdiff_of_subset (Finset.subset_univ T)
    simpa [Y, Finset.card_univ, Fintype.card_fin, hT_card] using this
  have hAZ'_le : ∀ A ∈ H, (A ∩ Z').card ≤ 1 := by
    intro A hA
    by_cases hAm : i ∈ A ∧ j ∉ A
    · by_cases hs : shiftSet i j A ∈ H
      · have hbd := mem_braceDaykin.mp (hsub ((shiftOp_mem_iff hij_ne).mpr (Or.inl ⟨hA, hs⟩)))
        have : A ∩ Z' ⊆ A ∩ Z := Finset.inter_subset_inter_left (Finset.erase_subset i Z)
        exact le_trans (Finset.card_le_card this) hbd
      · have hsm := shiftOp_mem_of_move hij_ne hA hAm.1 hAm.2
        have hbd := mem_braceDaykin.mp (hsub hsm)
        have hinc : A ∩ Z' ⊆ insert j (A.erase i) ∩ Z := by
          intro x hx
          rcases Finset.mem_inter.mp hx with ⟨hxA, hxZ'⟩
          exact Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hxZ', hxA⟩),
            Finset.mem_of_mem_erase hxZ'⟩
        exact le_trans (Finset.card_le_card hinc) hbd
    · have hs : shiftSet i j A ∈ H := by simpa [shiftSet, hAm] using hA
      have hbd := mem_braceDaykin.mp (hsub ((shiftOp_mem_iff hij_ne).mpr (Or.inl ⟨hA, hs⟩)))
      have : A ∩ Z' ⊆ A ∩ Z := Finset.inter_subset_inter_left (Finset.erase_subset i Z)
      exact le_trans (Finset.card_le_card this) hbd
  have hno_ijz : ∀ A ∈ H, i ∈ A → j ∈ A → A ∩ Z' = ∅ := by
    intro A hA hiA hjA
    have hbd := mem_braceDaykin.mp (hsub (shiftOp_mem_of_j hij_ne hA hjA))
    by_contra hne
    rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨z, hz⟩
    rcases Finset.mem_inter.mp hz with ⟨hzA, hzZ'⟩
    have hzi : z ≠ i := Finset.ne_of_mem_erase hzZ'
    have hsub2 : ({i, z} : Finset (Fin n)) ⊆ A ∩ Z := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hiA, hiZ⟩
      · exact Finset.mem_inter.mpr ⟨hzA, Finset.mem_of_mem_erase hzZ'⟩
    have hc2 := Finset.card_le_card hsub2
    rw [Finset.card_pair hzi.symm] at hc2
    omega
  let W : Fin n → Finset (Finset (Fin n)) := fun z => Y.powerset.filter fun S => insert z S ∈ H
  let V : Fin n → Finset (Finset (Fin n)) := fun z => Y.powerset.filter fun S => insert i (insert z S) ∈ H
  let U : Fin n → Finset (Finset (Fin n)) := fun z => Y.powerset.filter fun S => insert j (insert z S) ∈ H
  have hW_sub : ∀ z, W z ⊆ Y.powerset := fun z => Finset.filter_subset _ _
  have hV_sub : ∀ z, V z ⊆ Y.powerset := fun z => Finset.filter_subset _ _
  have hU_sub : ∀ z, U z ⊆ Y.powerset := fun z => Finset.filter_subset _ _
  have hV_le_W : ∀ z, (V z).card ≤ (W z).card := by
    intro z
    refine Finset.card_le_card fun S hS => ?_
    rcases Finset.mem_filter.mp hS with ⟨hSY, hSH⟩
    exact Finset.mem_filter.mpr ⟨hSY, hd _ hSH _ (Finset.subset_insert i _)⟩
  have hU_le_W : ∀ z, (U z).card ≤ (W z).card := by
    intro z
    refine Finset.card_le_card fun S hS => ?_
    rcases Finset.mem_filter.mp hS with ⟨hSY, hSH⟩
    exact Finset.mem_filter.mpr ⟨hSY, hd _ hSH _ (Finset.subset_insert j _)⟩
  have hW_ne : ∀ z, (W z).Nonempty := by
    intro z
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset Y), ?_⟩⟩
    simpa using singleton_mem_of_covering hd hc z
  have hUV_disj : ∀ z ∈ Z', ¬ ((U z).Nonempty ∧ (V z).Nonempty) := by
    intro z hzZ' ⟨⟨Su, hSu⟩, ⟨Sv, hSv⟩⟩
    have hU0 : insert j {z} ∈ H := by
      have h := (Finset.mem_filter.mp hSu).2
      exact hd _ h _ (fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl))
    have hV0 : insert i {z} ∈ H := by
      have h := (Finset.mem_filter.mp hSv).2
      exact hd _ h _ (fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl))
    have hzi : z ≠ i := Finset.ne_of_mem_erase hzZ'
    have hzj : z ≠ j := fun h => hjZ' (h ▸ hzZ')
    have hs_eq : shiftSet i j (insert i {z}) = insert j {z} := by
      have hi_in : i ∈ insert i ({z} : Finset (Fin n)) := Finset.mem_insert_self i _
      have hj_out : j ∉ insert i ({z} : Finset (Fin n)) := by simp [hij_ne.symm, hzj.symm]
      simp only [shiftSet, hi_in, hj_out, not_false_eq_true, and_self, ite_true]
      ext x
      simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
      constructor
      · rintro (rfl | ⟨hxi, rfl | rfl⟩)
        · exact Or.inl rfl
        · exact absurd rfl hxi
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr ⟨hzi, Or.inr rfl⟩
    have hmem : insert i {z} ∈ shiftOp i j H :=
      (shiftOp_mem_iff hij_ne).mpr (Or.inl ⟨hV0, by rw [hs_eq]; exact hU0⟩)
    have hbd := mem_braceDaykin.mp (hsub hmem)
    have heq_inter : insert i ({z} : Finset (Fin n)) ∩ Z = {i, z} := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, and_iff_left_iff_imp]
      rintro (rfl | rfl)
      · exact hiZ
      · exact Finset.mem_of_mem_erase hzZ'
    rw [heq_inter, Finset.card_pair hzi.symm] at hbd
    omega
  let P := Z'.filter fun z => (U z).Nonempty
  let Q := Z'.filter fun z => (V z).Nonempty
  have hPZ : P ⊆ Z' := Finset.filter_subset _ _
  have hQZ : Q ⊆ Z' := Finset.filter_subset _ _
  have hPQ_disj : Disjoint P Q := Finset.disjoint_left.mpr fun z hzP hzQ =>
    hUV_disj z (hPZ hzP) ⟨(Finset.mem_filter.mp hzP).2, (Finset.mem_filter.mp hzQ).2⟩
  have hP_ne : P.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hZj_card : (insert j Z').card = r + 1 := by
      rw [Finset.card_insert_of_notMem hjZ', hZ'_card]
    apply hh (insert j Z') hZj_card
    intro A hA
    refine mem_braceDaykin.mpr ?_
    by_cases hjA : j ∈ A
    · have h0 : A ∩ Z' = ∅ := by
        by_contra hne
        rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨z, hz⟩
        rcases Finset.mem_inter.mp hz with ⟨hzA, hzZ'⟩
        have hmemU : ∅ ∈ U z := Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.empty_subset Y),
           hd A hA _ (fun x hx => by
             simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hx
             rcases hx with rfl | rfl <;> assumption)⟩
        have hzP : z ∈ P := Finset.mem_filter.mpr ⟨hzZ', ⟨∅, hmemU⟩⟩
        rw [hemp] at hzP
        exact Finset.notMem_empty z hzP
      have hsub1 : A ∩ insert j Z' ⊆ {j} := by
        intro x hx
        rcases Finset.mem_inter.mp hx with ⟨hxA, hxZ⟩
        simp only [Finset.mem_insert] at hxZ
        rcases hxZ with rfl | hxZ'
        · exact Finset.mem_singleton_self _
        · exfalso
          have : x ∈ A ∩ Z' := Finset.mem_inter.mpr ⟨hxA, hxZ'⟩
          rw [h0] at this; exact Finset.notMem_empty x this
      calc (A ∩ insert j Z').card ≤ ({j} : Finset (Fin n)).card := Finset.card_le_card hsub1
        _ = 1 := Finset.card_singleton j
    · have : A ∩ insert j Z' = A ∩ Z' := by
        ext x; simp only [Finset.mem_inter, Finset.mem_insert]
        exact ⟨fun ⟨hxA, h⟩ => ⟨hxA, h.resolve_left (fun he => hjA (he ▸ hxA))⟩,
               fun ⟨hxA, h⟩ => ⟨hxA, Or.inr h⟩⟩
      rw [this]; exact hAZ'_le A hA
  have hQ_ne : Q.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hZi_card : (insert i Z').card = r + 1 := by
      rw [Finset.card_insert_of_notMem hiZ', hZ'_card]
    apply hh (insert i Z') hZi_card
    intro A hA
    refine mem_braceDaykin.mpr ?_
    by_cases hiA : i ∈ A
    · have h0 : A ∩ Z' = ∅ := by
        by_contra hne
        rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨z, hz⟩
        rcases Finset.mem_inter.mp hz with ⟨hzA, hzZ'⟩
        have hmemV : ∅ ∈ V z := Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.empty_subset Y),
           hd A hA _ (fun x hx => by
             simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hx
             rcases hx with rfl | rfl <;> assumption)⟩
        have hzQ : z ∈ Q := Finset.mem_filter.mpr ⟨hzZ', ⟨∅, hmemV⟩⟩
        rw [hemp] at hzQ
        exact Finset.notMem_empty z hzQ
      have hsub1 : A ∩ insert i Z' ⊆ {i} := by
        intro x hx
        rcases Finset.mem_inter.mp hx with ⟨hxA, hxZ⟩
        simp only [Finset.mem_insert] at hxZ
        rcases hxZ with rfl | hxZ'
        · exact Finset.mem_singleton_self _
        · exfalso
          have : x ∈ A ∩ Z' := Finset.mem_inter.mpr ⟨hxA, hxZ'⟩
          rw [h0] at this; exact Finset.notMem_empty x this
      calc (A ∩ insert i Z').card ≤ ({i} : Finset (Fin n)).card := Finset.card_le_card hsub1
        _ = 1 := Finset.card_singleton i
    · have : A ∩ insert i Z' = A ∩ Z' := by
        ext x; simp only [Finset.mem_inter, Finset.mem_insert]
        exact ⟨fun ⟨hxA, h⟩ => ⟨hxA, h.resolve_left (fun he => hiA (he ▸ hxA))⟩,
               fun ⟨hxA, h⟩ => ⟨hxA, Or.inr h⟩⟩
      rw [this]; exact hAZ'_le A hA
  -- Cross 1-union helper for (U a, V b, W_rest)
  have hcross_ab : ∀ a ∈ P, ∀ b ∈ Q,
      let e : ↥Z' ≃ Fin r := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hZ'_card])
      let G : Fin r → Finset (Finset (Fin n)) := fun t =>
        let z := (e.symm t).val
        if z = a then U a else if z = b then V b else W z
      ∀ f : Fin r → Finset (Fin n), (∀ t, f t ∈ G t) → Finset.univ.biUnion f ≠ Y := by
    intro a haP b hbQ e G f hf heq
    have hab : a ≠ b := fun h => Finset.disjoint_left.mp hPQ_disj haP (h ▸ hbQ)
    let lift : Fin r → Finset (Fin n) := fun t =>
      let z := (e.symm t).val
      if z = a then insert j (insert z (f t))
      else if z = b then insert i (insert z (f t))
      else insert z (f t)
    have hlift : ∀ t, lift t ∈ H := by
      intro t
      have hft := hf t
      dsimp [G] at hft
      dsimp [lift]
      split_ifs with h1 h2
      · rw [ite_eq_left h1] at hft; rw [h1] at *; exact (Finset.mem_filter.mp hft).2
      · rw [ite_eq_right h1, ite_eq_left h2] at hft; rw [h2] at *; exact (Finset.mem_filter.mp hft).2
      · rw [ite_eq_right h1, ite_eq_right h2] at hft; exact (Finset.mem_filter.mp hft).2
    have hbi : Finset.univ.biUnion lift = Finset.univ := by
      apply Finset.Subset.antisymm (Finset.subset_univ _)
      intro x _
      by_cases hxZ' : x ∈ Z'
      · refine Finset.mem_biUnion.mpr ⟨e ⟨x, hxZ'⟩, Finset.mem_univ _, ?_⟩
        have he_eq : (e.symm (e ⟨x, hxZ'⟩)).val = x := congrArg Subtype.val (e.symm_apply_apply _)
        dsimp [lift]; rw [he_eq]; split_ifs <;> simp
      · by_cases hxj : x = j
        · subst hxj
          refine Finset.mem_biUnion.mpr ⟨e ⟨a, hPZ haP⟩, Finset.mem_univ _, ?_⟩
          have he_eq : (e.symm (e ⟨a, hPZ haP⟩)).val = a := congrArg Subtype.val (e.symm_apply_apply _)
          dsimp [lift]; rw [he_eq]; simp
        · by_cases hxi : x = i
          · subst hxi
            refine Finset.mem_biUnion.mpr ⟨e ⟨b, hQZ hbQ⟩, Finset.mem_univ _, ?_⟩
            have he_eq : (e.symm (e ⟨b, hQZ hbQ⟩)).val = b := congrArg Subtype.val (e.symm_apply_apply _)
            dsimp [lift]; rw [he_eq]; simp [hab.symm]
          · have hxY : x ∈ Y := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by simp [T, hxj, hxi, hxZ']⟩
            have hxU : x ∈ Finset.univ.biUnion f := heq ▸ hxY
            rcases Finset.mem_biUnion.mp hxU with ⟨t, _, hxt⟩
            refine Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, ?_⟩
            dsimp [lift]; split_ifs <;> simp [hxt]
    have hdef := hu lift hlift
    rw [hbi, Finset.card_univ, Fintype.card_fin] at hdef
    omega
  have hpair_from : ∀ a ∈ P, ∀ b ∈ Q,
      ∀ z1 ∈ Z', ∀ z2 ∈ Z', z1 ≠ z2 →
      ((if z1 = a then U a else if z1 = b then V b else W z1).card +
       (if z2 = a then U a else if z2 = b then V b else W z2).card ≤ 2 ^ Y.card) := by
    intro a haP b hbQ z1 hz1 z2 hz2 hne
    let e : ↥Z' ≃ Fin r := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hZ'_card])
    let G : Fin r → Finset (Finset (Fin n)) := fun t =>
      let z := (e.symm t).val
      if z = a then U a else if z = b then V b else W z
    have hG_ne : ∀ t, (G t).Nonempty := by
      intro t; dsimp [G]; split_ifs
      · exact (Finset.mem_filter.mp haP).2
      · exact (Finset.mem_filter.mp hbQ).2
      · exact hW_ne _
    have hG_sub : ∀ t, G t ⊆ Y.powerset := by
      intro t; dsimp [G]; split_ifs
      · exact hU_sub a
      · exact hV_sub b
      · exact hW_sub _
    have hG_cu : ∀ f : Fin r → Finset (Fin n), (∀ t, f t ∈ G t) → Finset.univ.biUnion f ≠ Y :=
      hcross_ab a haP b hbQ
    have htne : e ⟨z1, hz1⟩ ≠ e ⟨z2, hz2⟩ := by
      intro h; exact hne (congrArg Subtype.val (e.injective h))
    have hp := cross_union_pair_from_tuple Y G hG_ne hG_sub hG_cu htne
    have h1 : (e.symm (e ⟨z1, hz1⟩)).val = z1 := congrArg Subtype.val (e.symm_apply_apply _)
    have h2 : (e.symm (e ⟨z2, hz2⟩)).val = z2 := congrArg Subtype.val (e.symm_apply_apply _)
    simpa [G, h1, h2] using hp
  have huv_pair : ∀ a ∈ P, ∀ b ∈ Q, (U a).card + (V b).card ≤ 2 ^ Y.card := by
    intro a haP b hbQ
    have hab : a ≠ b := fun h => Finset.disjoint_left.mp hPQ_disj haP (h ▸ hbQ)
    simpa [hab.symm] using hpair_from a haP b hbQ a (hPZ haP) b (hQZ hbQ) hab
  have hww_pair : ∀ z1 ∈ Z', ∀ z2 ∈ Z', z1 ≠ z2 →
      (∃ a ∈ P, ∃ b ∈ Q, a ≠ z1 ∧ a ≠ z2 ∧ b ≠ z1 ∧ b ≠ z2) →
      (W z1).card + (W z2).card ≤ 2 ^ Y.card := by
    intro z1 hz1 z2 hz2 hne ⟨a, haP, b, hbQ, ha1, ha2, hb1, hb2⟩
    simpa [ha1.symm, ha2.symm, hb1.symm, hb2.symm] using hpair_from a haP b hbQ z1 hz1 z2 hz2 hne
  have hvw_pair : ∀ b ∈ Q, ∀ z ∈ Z', z ≠ b → (∃ a ∈ P, a ≠ z) →
      (V b).card + (W z).card ≤ 2 ^ Y.card := by
    intro b hbQ z hz hne ⟨a, haP, haz⟩
    have hab : a ≠ b := fun h => Finset.disjoint_left.mp hPQ_disj haP (h ▸ hbQ)
    simpa [hab.symm, haz.symm, hne] using hpair_from a haP b hbQ b (hQZ hbQ) z hz hne.symm
  have huw_pair : ∀ a ∈ P, ∀ z ∈ Z', z ≠ a → (∃ b ∈ Q, b ≠ z) →
      (U a).card + (W z).card ≤ 2 ^ Y.card := by
    intro a haP z hz hne ⟨b, hbQ, hbz⟩
    have hab : a ≠ b := fun h => Finset.disjoint_left.mp hPQ_disj haP (h ▸ hbQ)
    simpa [hab, hne, hbz.symm] using hpair_from a haP b hbQ a (hPZ haP) z hz hne.symm
  have hW_le : ∀ z ∈ Z', (W z).card ≤ 2 ^ Y.card := fun z _ => by
    have := Finset.card_le_card (hW_sub z); rwa [Finset.card_powerset] at this
  have hsum_UVW : (∑ a ∈ P, (U a).card) + (∑ b ∈ Q, (V b).card) + (∑ z ∈ Z', (W z).card) ≤
      (r + 2) * 2 ^ Y.card := by
    by_cases hle : P.card ≤ Q.card
    · exact case_A_sum_sym Z' P Q (fun z => (U z).card) (fun z => (V z).card) (fun z => (W z).card)
        hZ'_card hPZ hQZ hPQ_disj (Finset.card_pos.mpr hP_ne) hle
        (fun a _ => hU_le_W a) (fun b _ => hV_le_W b) hW_le huv_pair hww_pair hvw_pair
    · have hswap := case_A_sum_sym Z' Q P (fun z => (V z).card) (fun z => (U z).card) (fun z => (W z).card)
        hZ'_card hQZ hPZ hPQ_disj.symm (Finset.card_pos.mpr hQ_ne) (by omega)
        (fun b _ => hV_le_W b) (fun a _ => hU_le_W a) hW_le
        (fun b hb a ha => by rw [Nat.add_comm]; exact huv_pair a ha b hb)
        (fun z1 hz1 z2 hz2 hne ⟨b, hb, a, ha, h1, h2, h3, h4⟩ =>
          hww_pair z1 hz1 z2 hz2 hne ⟨a, ha, b, hb, h3, h4, h1, h2⟩)
        huw_pair
      omega
  -- Count H by partitioning on A ∩ Z', i ∈ A, j ∈ A
  let H_emp := H.filter fun A => A ∩ Z' = ∅
  have hH_emp_le : H_emp.card ≤ 4 * 2 ^ Y.card := by
    have hsubE : H_emp ⊆ (Finset.univ \ Z').powerset := by
      intro A hA
      refine Finset.mem_powerset.mpr fun x hx => Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, ?_⟩
      intro hxZ'
      have : x ∈ A ∩ Z' := Finset.mem_inter.mpr ⟨hx, hxZ'⟩
      rw [(Finset.mem_filter.mp hA).2] at this
      exact Finset.notMem_empty x this
    have hcE := Finset.card_le_card hsubE
    rw [Finset.card_powerset] at hcE
    have hcard_sdiff : (Finset.univ \ Z').card = Y.card + 2 := by
      have hs := Finset.card_sdiff_of_subset (Finset.subset_univ Z')
      have hs' : (Finset.univ \ Z').card = n - r := by
        simpa [Finset.card_univ, Fintype.card_fin, hZ'_card] using hs
      omega
    rw [hcard_sdiff, pow_add] at hcE
    simpa [Nat.mul_comm] using hcE
  let H_slice : Fin n → Family n := fun z => H.filter fun A => A ∩ Z' = {z}
  have hH_slice_le : ∀ z ∈ Z', (H_slice z).card ≤
      (if z ∈ P then (U z).card else 0) + (if z ∈ Q then (V z).card else 0) + (W z).card := by
    intro z hzZ'
    let S0 := (H_slice z).filter fun A => i ∉ A ∧ j ∉ A
    let Si := (H_slice z).filter fun A => i ∈ A ∧ j ∉ A
    let Sj := (H_slice z).filter fun A => i ∉ A ∧ j ∈ A
    have hcov_sl : H_slice z ⊆ S0 ∪ Si ∪ Sj := by
      intro A hA
      have hA_H : A ∈ H := (Finset.mem_filter.mp hA).1
      have hA_z : A ∩ Z' = {z} := (Finset.mem_filter.mp hA).2
      simp only [Finset.mem_union, S0, Si, Sj, Finset.mem_filter]
      by_cases hiA : i ∈ A
      · by_cases hjA : j ∈ A
        · exfalso
          have := hno_ijz A hA_H hiA hjA
          rw [hA_z] at this
          exact Finset.singleton_ne_empty z this
        · exact Or.inl (Or.inr ⟨hA, hiA, hjA⟩)
      · by_cases hjA : j ∈ A
        · exact Or.inr ⟨hA, hiA, hjA⟩
        · exact Or.inl (Or.inl ⟨hA, hiA, hjA⟩)
    have hS0_le : S0.card ≤ (W z).card := by
      have hsub0 : S0 ⊆ (W z).image (fun S => insert z S) := by
        intro A hA
        rcases Finset.mem_filter.mp hA with ⟨hAs, hiA, hjA⟩
        rcases Finset.mem_filter.mp hAs with ⟨hAH, hAz⟩
        refine Finset.mem_image.mpr ⟨A.erase z, Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
        · refine Finset.mem_powerset.mpr fun x hx => ?_
          have hx_ne : x ≠ z := Finset.ne_of_mem_erase hx
          have hxA : x ∈ A := Finset.mem_of_mem_erase hx
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, ?_⟩
          simp only [T, Finset.mem_insert, not_or]
          refine ⟨fun h => hjA (h ▸ hxA), fun h => hiA (h ▸ hxA), fun hxZ' => ?_⟩
          have : x ∈ A ∩ Z' := Finset.mem_inter.mpr ⟨hxA, hxZ'⟩
          rw [hAz, Finset.mem_singleton] at this
          exact hx_ne this
        · have hzA : z ∈ A := (Finset.mem_inter.mp (by rw [hAz]; exact Finset.mem_singleton_self z)).1
          rwa [Finset.insert_erase hzA]
        · have hzA : z ∈ A := (Finset.mem_inter.mp (by rw [hAz]; exact Finset.mem_singleton_self z)).1
          exact Finset.insert_erase hzA
      exact le_trans (Finset.card_le_card hsub0) Finset.card_image_le
    have hSi_le : Si.card ≤ if z ∈ Q then (V z).card else 0 := by
      have hsubi : Si ⊆ (V z).image (fun S => insert i (insert z S)) := by
        intro A hA
        rcases Finset.mem_filter.mp hA with ⟨hAs, hiA, hjA⟩
        rcases Finset.mem_filter.mp hAs with ⟨hAH, hAz⟩
        have hzA : z ∈ A := (Finset.mem_inter.mp (by rw [hAz]; exact Finset.mem_singleton_self z)).1
        have hzi : z ≠ i := Finset.ne_of_mem_erase hzZ'
        let S := (A.erase i).erase z
        have heq_ins : insert i (insert z S) = A := by
          ext x
          by_cases h1 : x = i
          · subst h1; simp [hiA]
          · by_cases h2 : x = z
            · subst h2; simp [hzA]
            · simp [S, h1, h2]
        refine Finset.mem_image.mpr ⟨S, Finset.mem_filter.mpr ⟨?_, ?_⟩, heq_ins⟩
        · refine Finset.mem_powerset.mpr fun x hx => ?_
          have hxz : x ≠ z := Finset.ne_of_mem_erase hx
          have hxi : x ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
          have hxA : x ∈ A := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, ?_⟩
          simp only [T, Finset.mem_insert, not_or]
          refine ⟨fun h => hjA (h ▸ hxA), hxi, fun hxZ' => ?_⟩
          have : x ∈ A ∩ Z' := Finset.mem_inter.mpr ⟨hxA, hxZ'⟩
          rw [hAz, Finset.mem_singleton] at this
          exact hxz this
        · rwa [heq_ins]
      by_cases hzQ : z ∈ Q
      · simp only [hzQ, ite_true]
        exact le_trans (Finset.card_le_card hsubi) Finset.card_image_le
      · simp only [hzQ, ite_false]
        have hVe : V z = ∅ := Finset.not_nonempty_iff_eq_empty.mp fun hne =>
          hzQ (Finset.mem_filter.mpr ⟨hzZ', hne⟩)
        rw [hVe, Finset.image_empty] at hsubi
        exact Nat.le_zero.mpr (Finset.card_eq_zero.mpr (Finset.subset_empty.mp hsubi))
    have hSj_le : Sj.card ≤ if z ∈ P then (U z).card else 0 := by
      have hsubj : Sj ⊆ (U z).image (fun S => insert j (insert z S)) := by
        intro A hA
        rcases Finset.mem_filter.mp hA with ⟨hAs, hiA, hjA⟩
        rcases Finset.mem_filter.mp hAs with ⟨hAH, hAz⟩
        have hzA : z ∈ A := (Finset.mem_inter.mp (by rw [hAz]; exact Finset.mem_singleton_self z)).1
        let S := (A.erase j).erase z
        have heq_ins : insert j (insert z S) = A := by
          ext x
          by_cases h1 : x = j
          · subst h1; simp [hjA]
          · by_cases h2 : x = z
            · subst h2; simp [hzA]
            · simp [S, h1, h2]
        refine Finset.mem_image.mpr ⟨S, Finset.mem_filter.mpr ⟨?_, ?_⟩, heq_ins⟩
        · refine Finset.mem_powerset.mpr fun x hx => ?_
          have hxz : x ≠ z := Finset.ne_of_mem_erase hx
          have hxj : x ≠ j := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
          have hxA : x ∈ A := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, ?_⟩
          simp only [T, Finset.mem_insert, not_or]
          refine ⟨hxj, fun h => hiA (h ▸ hxA), fun hxZ' => ?_⟩
          have : x ∈ A ∩ Z' := Finset.mem_inter.mpr ⟨hxA, hxZ'⟩
          rw [hAz, Finset.mem_singleton] at this
          exact hxz this
        · rwa [heq_ins]
      by_cases hzP : z ∈ P
      · simp only [hzP, ite_true]
        exact le_trans (Finset.card_le_card hsubj) Finset.card_image_le
      · simp only [hzP, ite_false]
        have hUe : U z = ∅ := Finset.not_nonempty_iff_eq_empty.mp fun hne =>
          hzP (Finset.mem_filter.mpr ⟨hzZ', hne⟩)
        rw [hUe, Finset.image_empty] at hsubj
        exact Nat.le_zero.mpr (Finset.card_eq_zero.mpr (Finset.subset_empty.mp hsubj))
    have hc1 := Finset.card_le_card hcov_sl
    have hc2 := Finset.card_union_le (S0 ∪ Si) Sj
    have hc3 := Finset.card_union_le S0 Si
    omega
  have hH_part : H ⊆ H_emp ∪ Z'.biUnion H_slice := by
    intro A hA
    have hle1 := hAZ'_le A hA
    by_cases h0 : A ∩ Z' = ∅
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hA, h0⟩)
    · rcases Finset.card_eq_one.mp (show (A ∩ Z').card = 1 by
        have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0); omega) with ⟨z, hz⟩
      have hzZ' : z ∈ Z' := (Finset.mem_inter.mp (by rw [hz]; exact Finset.mem_singleton_self z)).2
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨z, hzZ', Finset.mem_filter.mpr ⟨hA, hz⟩⟩)
  have hsum_P : ∑ z ∈ Z', (if z ∈ P then (U z).card else 0) = ∑ a ∈ P, (U a).card := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hPZ]
  have hsum_Q : ∑ z ∈ Z', (if z ∈ Q then (V z).card else 0) = ∑ b ∈ Q, (V b).card := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hQZ]
  have hH_le : H.card ≤ (r + 6) * 2 ^ Y.card := by
    calc H.card ≤ (H_emp ∪ Z'.biUnion H_slice).card := Finset.card_le_card hH_part
      _ ≤ H_emp.card + (Z'.biUnion H_slice).card := Finset.card_union_le _ _
      _ ≤ H_emp.card + ∑ z ∈ Z', (H_slice z).card := Nat.add_le_add_left Finset.card_biUnion_le _
      _ ≤ 4 * 2 ^ Y.card + ∑ z ∈ Z',
            ((if z ∈ P then (U z).card else 0) + (if z ∈ Q then (V z).card else 0) + (W z).card) :=
          Nat.add_le_add hH_emp_le (Finset.sum_le_sum hH_slice_le)
      _ = 4 * 2 ^ Y.card + ((∑ a ∈ P, (U a).card) + (∑ b ∈ Q, (V b).card) + (∑ z ∈ Z', (W z).card)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum_P, hsum_Q]
      _ ≤ 4 * 2 ^ Y.card + (r + 2) * 2 ^ Y.card := Nat.add_le_add_left hsum_UVW _
      _ = (r + 6) * 2 ^ Y.card := by rw [← Nat.add_mul]; congr 1; omega
  calc 2 ^ (r + 2) * H.card ≤ 2 ^ (r + 2) * ((r + 6) * 2 ^ Y.card) := Nat.mul_le_mul_left _ hH_le
    _ = (r + 6) * (2 ^ (r + 2) * 2 ^ Y.card) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ (r + 2)) (r + 6), Nat.mul_assoc]
    _ = (r + 6) * 2 ^ (r + 2 + Y.card) := by rw [← pow_add]
    _ = (r + 6) * 2 ^ n := by rw [hY_card, show r + 2 + (n - (r + 2)) = n by omega]

private lemma shifted_pair_of_le {n : ℕ} {H : Family n} (hsh : IsShifted H)
    {a b x y : Fin n} (hab : a < b) (hxy : x < y) (hax : a ≤ x) (hby : b ≤ y)
    (hmem : ({a, b} : Finset (Fin n)) ∈ H) : ({x, y} : Finset (Fin n)) ∈ H := by
  have h1 : ({a, y} : Finset (Fin n)) ∈ H := by
    by_cases heq : b = y
    · rwa [← heq]
    · have hlt : b < y := lt_of_le_of_ne hby heq
      have hne_ay : a ≠ y := ne_of_lt (lt_of_lt_of_le hab hby)
      have hs := hsh b y hlt {a, b} hmem (by simp) (by simp [hne_ay.symm, Ne.symm heq])
      have he : insert y (({a, b} : Finset (Fin n)).erase b) = {a, y} := by
        ext z; simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro (rfl | ⟨hzb, rfl | rfl⟩)
          · exact Or.inr rfl
          · exact Or.inl rfl
          · exact absurd rfl hzb
        · rintro (rfl | rfl)
          · exact Or.inr ⟨ne_of_lt hab, Or.inl rfl⟩
          · exact Or.inl rfl
      rwa [he] at hs
  by_cases heq : a = x
  · rwa [← heq]
  · have hlt : a < x := lt_of_le_of_ne hax heq
    have hs := hsh a x hlt {a, y} h1 (by simp) (by simp [Ne.symm heq, ne_of_lt hxy])
    have he : insert x (({a, y} : Finset (Fin n)).erase a) = {x, y} := by
      ext z; simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
      constructor
      · rintro (rfl | ⟨hza, rfl | rfl⟩)
        · exact Or.inl rfl
        · exact absurd rfl hza
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr ⟨ne_of_gt (lt_of_le_of_lt hax hxy), Or.inr rfl⟩
    rwa [he] at hs

private lemma shifted_triple_of_le {n : ℕ} {H : Family n} (hsh : IsShifted H)
    {a b c x y z : Fin n}
    (hab : a < b) (hbc : b < c) (hxy : x < y) (hyz : y < z)
    (hax : a ≤ x) (hby : b ≤ y) (hcz : c ≤ z)
    (hmem : ({a, b, c} : Finset (Fin n)) ∈ H) : ({x, y, z} : Finset (Fin n)) ∈ H := by
  have h1 : ({a, b, z} : Finset (Fin n)) ∈ H := by
    by_cases heq : c = z
    · rwa [← heq]
    · have hlt : c < z := lt_of_le_of_ne hcz heq
      have hne_az : z ≠ a := ne_of_gt (lt_of_lt_of_le (lt_trans hab hbc) hcz)
      have hne_bz : z ≠ b := ne_of_gt (lt_of_lt_of_le hbc hcz)
      have hs := hsh c z hlt {a, b, c} hmem (by simp) (by simp [hne_az, hne_bz, Ne.symm heq])
      have he : insert z (({a, b, c} : Finset (Fin n)).erase c) = {a, b, z} := by
        ext w; simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro (rfl | ⟨hwc, rfl | rfl | rfl⟩)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact absurd rfl hwc
        · rintro (rfl | rfl | rfl)
          · exact Or.inr ⟨ne_of_lt (lt_trans hab hbc), Or.inl rfl⟩
          · exact Or.inr ⟨ne_of_lt hbc, Or.inr (Or.inl rfl)⟩
          · exact Or.inl rfl
      rwa [he] at hs
  have h2 : ({a, y, z} : Finset (Fin n)) ∈ H := by
    by_cases heq : b = y
    · rwa [← heq]
    · have hlt : b < y := lt_of_le_of_ne hby heq
      have hne_ya : y ≠ a := ne_of_gt (lt_of_lt_of_le hab hby)
      have hs := hsh b y hlt {a, b, z} h1 (by simp) (by simp [hne_ya, Ne.symm heq, ne_of_lt hyz])
      have he : insert y (({a, b, z} : Finset (Fin n)).erase b) = {a, y, z} := by
        ext w; simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro (rfl | ⟨hwb, rfl | rfl | rfl⟩)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact absurd rfl hwb
          · exact Or.inr (Or.inr rfl)
        · rintro (rfl | rfl | rfl)
          · exact Or.inr ⟨ne_of_lt hab, Or.inl rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨ne_of_gt (lt_of_le_of_lt hby hyz), Or.inr (Or.inr rfl)⟩
      rwa [he] at hs
  by_cases heq : a = x
  · rwa [← heq]
  · have hlt : a < x := lt_of_le_of_ne hax heq
    have hs := hsh a x hlt {a, y, z} h2 (by simp)
      (by simp [Ne.symm heq, ne_of_lt hxy, ne_of_lt (lt_trans hxy hyz)])
    have he : insert x (({a, y, z} : Finset (Fin n)).erase a) = {x, y, z} := by
      ext w; simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
      constructor
      · rintro (rfl | ⟨hwa, rfl | rfl | rfl⟩)
        · exact Or.inl rfl
        · exact absurd rfl hwa
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr ⟨ne_of_gt (lt_of_le_of_lt hax hxy), Or.inr (Or.inl rfl)⟩
        · exact Or.inr ⟨ne_of_gt (lt_of_le_of_lt hax (lt_trans hxy hyz)), Or.inr (Or.inr rfl)⟩
    rwa [he] at hs

private lemma exists_two_ge_in_card {n k : ℕ} (hk : 2 ≤ k) {Z : Finset (Fin n)} (hZ : Z.card = k) :
    ∃ x ∈ Z, ∃ y ∈ Z, x < y ∧ k - 2 ≤ x.val := by
  let L : Finset (Fin n) := Finset.univ.filter fun u => u.val < k - 2
  have hL_card : L.card ≤ k - 2 := by
    have hinj : Set.InjOn Fin.val (L : Set (Fin n)) := fun _ _ _ _ h => Fin.ext h
    have hsub : L.image Fin.val ⊆ Finset.range (k - 2) := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨u, hu, rfl⟩
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hu).2
    calc L.card = (L.image Fin.val).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (k - 2)).card := Finset.card_le_card hsub
      _ = k - 2 := Finset.card_range _
  let R := Z \ L
  have hR_card : 2 ≤ R.card := by
    have h1 : (Z ∩ L).card ≤ L.card := Finset.card_le_card Finset.inter_subset_right
    have h2 : R.card = Z.card - (Z ∩ L).card := by
      have : R = Z \ (Z ∩ L) := by ext u; simp [R]
      rw [this, Finset.card_sdiff_of_subset Finset.inter_subset_left]
    omega
  rcases Finset.one_lt_card.mp (by omega : 1 < R.card) with ⟨u, hu, v, hv, huv⟩
  have huL : k - 2 ≤ u.val := by
    have := (Finset.mem_sdiff.mp hu).2
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at this
    exact this
  have hvL : k - 2 ≤ v.val := by
    have := (Finset.mem_sdiff.mp hv).2
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at this
    exact this
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · exact ⟨u, (Finset.mem_sdiff.mp hu).1, v, (Finset.mem_sdiff.mp hv).1, hlt, huL⟩
  · exact ⟨v, (Finset.mem_sdiff.mp hv).1, u, (Finset.mem_sdiff.mp hu).1, hgt, hvL⟩

private lemma noHole_of_shifted_pair {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) {H : Family n}
    (hsh : IsShifted H)
    (hpair : ({⟨k - 2, by omega⟩, ⟨k - 1, by omega⟩} : Finset (Fin n)) ∈ H) :
    noHole H k := by
  intro Z hZ
  rcases exists_two_ge_in_card hk hZ with ⟨x, hxZ, y, hyZ, hxy, hge⟩
  have hmem : ({x, y} : Finset (Fin n)) ∈ H :=
    shifted_pair_of_le hsh (show (⟨k - 2, by omega⟩ : Fin n) < ⟨k - 1, by omega⟩ by
      change k - 2 < k - 1; omega)
      hxy (show k - 2 ≤ x.val from hge) (show k - 1 ≤ y.val by have : x.val < y.val := hxy; omega)
      hpair
  exact not_subset_braceDaykin_of_pair (ne_of_lt hxy) hxZ hyZ hmem

private lemma pair_mem_of_shifted_noHole {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) {H : Family n}
    (hd : IsDownSet H) (hsh : IsShifted H) (hh : noHole H k) :
    ({⟨k - 2, by omega⟩, ⟨k - 1, by omega⟩} : Finset (Fin n)) ∈ H := by
  let Z : Finset (Fin n) := Finset.univ.filter fun u => u.val < k
  have hZ_card : Z.card = k := by
    have hinj : Set.InjOn Fin.val (Z : Set (Fin n)) := fun _ _ _ _ h => Fin.ext h
    have heq : Z.image Fin.val = Finset.range k := by
      ext m
      simp only [Finset.mem_image, Z, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      exact ⟨fun ⟨u, hu, hEq⟩ => hEq ▸ hu, fun hm => ⟨⟨m, by omega⟩, hm, rfl⟩⟩
    rw [← Finset.card_image_of_injOn hinj, heq, Finset.card_range]
  rcases exists_pair_of_not_subset_braceDaykin hd (hh Z hZ_card) with ⟨x, hxZ, y, hyZ, hxy, hmem⟩
  have hxlt : x.val < k := (Finset.mem_filter.mp hxZ).2
  have hylt : y.val < k := (Finset.mem_filter.mp hyZ).2
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact shifted_pair_of_le hsh hlt (show (⟨k - 2, by omega⟩ : Fin n) < ⟨k - 1, by omega⟩ by
      change k - 2 < k - 1; omega) (show x.val ≤ k - 2 by have : x.val < y.val := hlt; omega)
      (show y.val ≤ k - 1 by omega) hmem
  · rw [Finset.pair_comm] at hmem
    exact shifted_pair_of_le hsh hgt (show (⟨k - 2, by omega⟩ : Fin n) < ⟨k - 1, by omega⟩ by
      change k - 2 < k - 1; omega) (show y.val ≤ k - 2 by have : y.val < x.val := hgt; omega)
      (show x.val ≤ k - 1 by omega) hmem

private lemma singleton_mem_of_shifted {n : ℕ} {H : Family n} (hsh : IsShifted H)
    {a b : Fin n} (hab : a ≤ b) (hmem : ({a} : Finset (Fin n)) ∈ H) :
    ({b} : Finset (Fin n)) ∈ H := by
  by_cases heq : a = b
  · rwa [← heq]
  · have hlt : a < b := lt_of_le_of_ne hab heq
    have hs := hsh a b hlt {a} hmem (by simp) (by simp [Ne.symm heq])
    simpa using hs

private lemma split_last_card {y : ℕ} (hy : 1 ≤ y) (A : Family y) :
    let xl : Fin y := ⟨y - 1, by omega⟩
    let Ain : Family (y - 1) := Finset.univ.powerset.filter fun S =>
      insert xl (S.image (fun u => ⟨u.val, by omega⟩)) ∈ A
    let Aout : Family (y - 1) := Finset.univ.powerset.filter fun S =>
      S.image (fun u => ⟨u.val, by omega⟩) ∈ A
    A.card = Ain.card + Aout.card := by
  intro xl Ain Aout
  let A1 := A.filter fun B => xl ∈ B
  let A0 := A.filter fun B => xl ∉ B
  have hpart : A.card = A1.card + A0.card :=
    (Finset.card_filter_add_card_filter_not (s := A) (fun B => xl ∈ B)).symm
  have hc1 : A1.card = Ain.card := by
    refine Finset.card_bij (fun B _ => Finset.univ.filter fun u : Fin (y - 1) => ⟨u.val, by omega⟩ ∈ B)
      ?_ ?_ ?_
    · intro B hB
      rcases Finset.mem_filter.mp hB with ⟨hBA, hxlB⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
      have heq : insert xl ((Finset.univ.filter fun u : Fin (y - 1) => ⟨u.val, by omega⟩ ∈ B).image
          (fun u => ⟨u.val, by omega⟩)) = B := by
        ext w
        simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (rfl | ⟨u, hu, rfl⟩)
          · exact hxlB
          · exact hu
        · intro hw
          by_cases hwx : w = xl
          · exact Or.inl hwx
          · right
            have hlt : w.val < y - 1 := by
              have := w.isLt
              have : w.val ≠ y - 1 := fun h => hwx (Fin.ext h)
              omega
            exact ⟨⟨w.val, hlt⟩, hw, rfl⟩
      rwa [heq]
    · intro B1 hB1 B2 hB2 heq
      have h1 : xl ∈ B1 := (Finset.mem_filter.mp hB1).2
      have h2 : xl ∈ B2 := (Finset.mem_filter.mp hB2).2
      ext w
      by_cases hwx : w = xl
      · subst hwx; simp [h1, h2]
      · have hlt : w.val < y - 1 := by
          have := w.isLt
          have : w.val ≠ y - 1 := fun h => hwx (Fin.ext h)
          omega
        have := Finset.ext_iff.mp heq ⟨w.val, hlt⟩
        simpa using this
    · intro S hS
      refine ⟨insert xl (S.image (fun u => ⟨u.val, by omega⟩)),
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hS).2, Finset.mem_insert_self _ _⟩, ?_⟩
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image]
      constructor
      · rintro (he | ⟨v, hv, hEq⟩)
        · exfalso; have := congrArg Fin.val he; dsimp [xl] at this; omega
        · have : v = u := Fin.ext (by have := congrArg (fun z : Fin y => z.val) hEq; exact this)
          rwa [← this]
      · intro hu; exact Or.inr ⟨u, hu, rfl⟩
  have hc0 : A0.card = Aout.card := by
    refine Finset.card_bij (fun B _ => Finset.univ.filter fun u : Fin (y - 1) => ⟨u.val, by omega⟩ ∈ B)
      ?_ ?_ ?_
    · intro B hB
      rcases Finset.mem_filter.mp hB with ⟨hBA, hxlB⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
      have heq : (Finset.univ.filter fun u : Fin (y - 1) => ⟨u.val, by omega⟩ ∈ B).image
          (fun u => ⟨u.val, by omega⟩) = B := by
        ext w
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨u, hu, rfl⟩; exact hu
        · intro hw
          have hlt : w.val < y - 1 := by
            have := w.isLt
            have : w.val ≠ y - 1 := fun h => hxlB (by rwa [show xl = w from Fin.ext h.symm])
            omega
          exact ⟨⟨w.val, hlt⟩, hw, rfl⟩
      rwa [heq]
    · intro B1 hB1 B2 hB2 heq
      have h1 : xl ∉ B1 := (Finset.mem_filter.mp hB1).2
      have h2 : xl ∉ B2 := (Finset.mem_filter.mp hB2).2
      ext w
      by_cases hwx : w = xl
      · subst hwx; simp [h1, h2]
      · have hlt : w.val < y - 1 := by
          have := w.isLt
          have : w.val ≠ y - 1 := fun h => hwx (Fin.ext h)
          omega
        have := Finset.ext_iff.mp heq ⟨w.val, hlt⟩
        simpa using this
    · intro S hS
      refine ⟨S.image (fun u => ⟨u.val, by omega⟩), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hS).2, ?_⟩, ?_⟩
      · intro hmem
        rcases Finset.mem_image.mp hmem with ⟨u, _, hEq⟩
        have := congrArg Fin.val hEq; dsimp [xl] at this; omega
      · ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨v, hv, hEq⟩
          have : v = u := Fin.ext (by have := congrArg (fun z : Fin y => z.val) hEq; exact this)
          rwa [← this]
        · intro hu; exact ⟨u, hu, rfl⟩
  omega

private lemma theorem14_i_aux : ∀ s : ℕ, ∀ r y : ℕ, r + y ≤ s → ∀ hr : 3 ≤ r, 2 ≤ y →
    ∀ G : Fin r → Family y,
      (∀ k, IsDownSet (G k)) →
      (∀ k, (G k).Nonempty) →
      covering (G ⟨0, by omega⟩) →
      (∀ f : Fin r → Finset (Fin y), (∀ k, f k ∈ G k) → Finset.univ.biUnion f ≠ Finset.univ) →
      4 * ∑ k : Fin r, (G k).card ≤ (r + 2) * 2 ^ y := by
  intro s
  induction s with
  | zero => intro r y hs hr; omega
  | succ s ih =>
    intro r y hs hr hy G hd hne hc hcu
    obtain ⟨G', hG'c, hG'd, hG'ne, hG'cov, hG'cu, hG'sh⟩ :=
      exists_sim_shifted (by omega : 0 < r) G hd hne hc hcu
    have hsum_eq : ∑ k : Fin r, (G k).card = ∑ k : Fin r, (G' k).card :=
      Finset.sum_congr rfl fun k _ => (hG'c k).symm
    rw [hsum_eq]
    by_cases hy2 : y = 2
    · subst hy2
      have hother : ∀ k : Fin r, k.val ≠ 0 → (G' k).card ≤ 1 := by
        intro k hk
        have hsub : G' k ⊆ {∅} := by
          intro A hA
          simp only [Finset.mem_singleton]
          by_contra hAne
          rcases Finset.nonempty_iff_ne_empty.mpr hAne with ⟨a, haA⟩
          let b : Fin 2 := ⟨1 - a.val, by omega⟩
          let f : Fin r → Finset (Fin 2) := fun t =>
            if t = k then {a} else if t.val = 0 then {b} else ∅
          have hf : ∀ t, f t ∈ G' t := by
            intro t; dsimp [f]; split_ifs with h1 h2
            · subst h1; exact hG'd t A hA {a} (Finset.singleton_subset_iff.mpr haA)
            · have : t = ⟨0, by omega⟩ := Fin.ext h2
              rw [this]; exact singleton_mem_of_covering (hG'd _) hG'cov b
            · exact empty_mem_of_nonempty (hG'd t) (hG'ne t)
          apply hG'cu f hf
          ext w
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
          by_cases hwa : w = a
          · exact ⟨k, by simp [f, hwa]⟩
          · refine ⟨⟨0, by omega⟩, ?_⟩
            have hne0 : (⟨0, by omega⟩ : Fin r) ≠ k := fun h => hk (congrArg Fin.val h).symm
            simp only [f, hne0, ite_false, ite_true, Finset.mem_singleton]
            exact Fin.ext (by have := a.isLt; have := w.isLt; have : w.val ≠ a.val := fun h => hwa (Fin.ext h); dsimp [b]; omega)
        simpa using Finset.card_le_card hsub
      have h0_le : (G' ⟨0, by omega⟩).card ≤ 3 := by
        have hsub : G' ⟨0, by omega⟩ ⊆ Finset.univ.powerset.erase Finset.univ := by
          intro A hA
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_powerset.mpr (Finset.subset_univ A)⟩
          intro hAu
          let f : Fin r → Finset (Fin 2) := fun t => if t.val = 0 then A else ∅
          have hf : ∀ t, f t ∈ G' t := by
            intro t; dsimp [f]; split_ifs with h0
            · have : t = ⟨0, by omega⟩ := Fin.ext h0
              rwa [this]
            · exact empty_mem_of_nonempty (hG'd t) (hG'ne t)
          apply hG'cu f hf
          ext w
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
          exact ⟨⟨0, by omega⟩, by simp [f, hAu]⟩
        have hc0 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_powerset.mpr (Finset.Subset.refl _)),
            Finset.card_powerset, Finset.card_univ, Fintype.card_fin] at hc0
        exact hc0
      have hsum_le : ∑ k : Fin r, (G' k).card ≤ r + 2 := by
        let k0 : Fin r := ⟨0, by omega⟩
        have hsplit : ∑ k ∈ Finset.univ.erase k0, (G' k).card + (G' k0).card = ∑ k : Fin r, (G' k).card :=
          Finset.sum_erase_add Finset.univ (fun k => (G' k).card) (Finset.mem_univ k0)
        have hrest : ∑ k ∈ Finset.univ.erase k0, (G' k).card ≤ r - 1 := by
          calc ∑ k ∈ Finset.univ.erase k0, (G' k).card
              ≤ ∑ _k ∈ Finset.univ.erase k0, 1 :=
                Finset.sum_le_sum fun k hk => hother k (fun h => Finset.ne_of_mem_erase hk (Fin.ext h))
            _ = (Finset.univ.erase k0).card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
            _ = r - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        have h0_le' : (G' k0).card ≤ 3 := h0_le
        calc ∑ k : Fin r, (G' k).card = ∑ k ∈ Finset.univ.erase k0, (G' k).card + (G' k0).card := hsplit.symm
          _ ≤ (r - 1) + 3 := Nat.add_le_add hrest h0_le'
          _ = r + 2 := by omega
      omega
    · have hy3 : 3 ≤ y := by omega
      let x0 : Fin y := ⟨0, by omega⟩
      let xl : Fin y := ⟨y - 1, by omega⟩
      have h2y_ge : 4 ≤ 2 ^ y := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ y := Nat.pow_le_pow_right (by omega) (by omega)
      -- Branch 1: some j != 0 has {xl} not in G' j
      by_cases hb1 : ∃ j : Fin r, j.val ≠ 0 ∧ ({xl} : Finset (Fin y)) ∉ G' j
      · rcases hb1 with ⟨j, hj0, hnot_xl⟩
        have hj_le : (G' j).card ≤ 1 := by
          have hsub : G' j ⊆ {∅} := by
            intro A hA
            simp only [Finset.mem_singleton]
            by_contra hneA
            rcases Finset.nonempty_iff_ne_empty.mpr hneA with ⟨z, hzA⟩
            have hz_in : ({z} : Finset (Fin y)) ∈ G' j :=
              hG'd j A hA {z} (Finset.singleton_subset_iff.mpr hzA)
            exact hnot_xl (singleton_mem_of_shifted (hG'sh j) (by show z.val ≤ y - 1; omega) hz_in)
          simpa using Finset.card_le_card hsub
        have hsum_split : ∑ k : Fin r, (G' k).card =
            ∑ k ∈ Finset.univ.erase j, (G' k).card + (G' j).card :=
          (Finset.sum_erase_add _ _ (Finset.mem_univ j)).symm
        let embR : Fin (r - 1) → Fin r := fun i =>
          if i.val < j.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩
        have hembR_ne : ∀ i, embR i ≠ j := by
          intro i; dsimp [embR]; split_ifs with hlt
          · intro h; have := congrArg Fin.val h; dsimp at this; omega
          · intro h; have := congrArg Fin.val h; dsimp at this; omega
        have hembR_inj : Function.Injective embR := by
          intro i1 i2 heq
          have hv : (embR i1).val = (embR i2).val := congrArg Fin.val heq
          dsimp [embR] at hv
          split_ifs at hv <;> (dsimp at hv; exact Fin.ext (by omega))
        let G'' : Fin (r - 1) → Family y := fun i => G' (embR i)
        have hj_succ_sum : ∑ i : Fin (r - 1), (G'' i).card =
            ∑ k ∈ Finset.univ.erase j, (G' k).card := by
          refine Finset.sum_bij (fun i _ => embR i) ?_ ?_ ?_ ?_
          · intro i _; exact Finset.mem_erase.mpr ⟨hembR_ne i, Finset.mem_univ _⟩
          · intro i1 _ i2 _ heq; exact hembR_inj heq
          · intro k hk
            have hk_ne : k.val ≠ j.val := fun h => Finset.ne_of_mem_erase hk (Fin.ext h)
            by_cases hlt : k.val < j.val
            · exact ⟨⟨k.val, by omega⟩, Finset.mem_univ _, by dsimp [embR]; rw [ite_eq_left hlt]⟩
            · refine ⟨⟨k.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
              dsimp [embR]; rw [ite_eq_right (by omega : ¬ k.val - 1 < j.val)]
              exact Fin.ext (by dsimp; omega)
          · intro i _; rfl
        have hG''_cu : ∀ f : Fin (r - 1) → Finset (Fin y),
            (∀ i, f i ∈ G'' i) → Finset.univ.biUnion f ≠ Finset.univ := by
          intro f hf heq
          let g : Fin r → Finset (Fin y) := fun k =>
            if hlt : k.val < j.val then f ⟨k.val, by have := j.isLt; omega⟩
            else if k.val = j.val then ∅
            else f ⟨k.val - 1, by omega⟩
          have hg : ∀ k, g k ∈ G' k := by
            intro k; dsimp [g]; split_ifs with hlt heq_j
            · have hfm := hf ⟨k.val, by omega⟩
              dsimp [G'', embR] at hfm; rwa [ite_eq_left hlt] at hfm
            · exact empty_mem_of_nonempty (hG'd k) (hG'ne k)
            · have hfm := hf ⟨k.val - 1, by omega⟩
              dsimp [G'', embR] at hfm
              rw [ite_eq_right (by omega : ¬ k.val - 1 < j.val)] at hfm
              have hfin : (⟨k.val - 1 + 1, by omega⟩ : Fin r) = k := Fin.ext (by dsimp; omega)
              rwa [hfin] at hfm
          apply hG'cu g hg
          apply Finset.Subset.antisymm (Finset.subset_univ _)
          intro w _
          have hwU : w ∈ Finset.univ.biUnion f := heq ▸ Finset.mem_univ w
          rcases Finset.mem_biUnion.mp hwU with ⟨i, _, hwi⟩
          refine Finset.mem_biUnion.mpr ⟨embR i, Finset.mem_univ _, ?_⟩
          dsimp [g, embR]
          by_cases hlt : i.val < j.val
          · simp [hlt, hwi]
          · have h1 : ¬ (i.val + 1 < j.val) := by omega
            have h2 : ¬ (i.val + 1 = j.val) := by omega
            simpa [hlt, h1, h2] using hwi
        rw [hsum_split, ← hj_succ_sum]
        by_cases hr3 : r = 3
        · have hpair : ∑ i : Fin (r - 1), (G'' i).card ≤ 2 ^ y := by
            have h := cross_union_tuple_sum_bound (by omega : 2 ≤ r - 1) Finset.univ G''
              (fun i => hG'ne _)
              (fun i => fun A _ => Finset.mem_powerset.mpr (Finset.subset_univ A))
              hG''_cu
            rw [Finset.card_univ, Fintype.card_fin] at h
            have hmul : (r - 1) * 2 ^ y = 2 * 2 ^ y := by rw [show r - 1 = 2 by omega]
            omega
          have h5 : (r + 2) * 2 ^ y = 5 * 2 ^ y := by rw [hr3]
          omega
        · have hr4 : 4 ≤ r := by omega
          have h0_emb : embR ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
            dsimp [embR]; rw [ite_eq_left (by omega : 0 < j.val)]
          have hih := ih (r - 1) y (by omega) (by omega) hy G''
            (fun i => hG'd _) (fun i => hG'ne _)
            (by dsimp [G'']; rwa [h0_emb])
            hG''_cu
          have hmul : (r - 1 + 2) * 2 ^ y + 2 ^ y = (r + 2) * 2 ^ y := by
            rw [show (r - 1 + 2) * 2 ^ y + 2 ^ y = (r - 1 + 2) * 2 ^ y + 1 * 2 ^ y by rw [Nat.one_mul],
                ← Nat.add_mul]
            congr 1; omega
          omega
      · push Not at hb1
        -- All j != 0 have {xl} in G' j
        -- Branch 2: {x0, xl} not in G' 0 AND all j != 0 have {x0} not in G' j
        by_cases hb2 : ({x0, xl} : Finset (Fin y)) ∉ G' ⟨0, by omega⟩ ∧
            ∀ j : Fin r, j.val ≠ 0 → ({x0} : Finset (Fin y)) ∉ G' j
        · rcases hb2 with ⟨hno0l, hnox0⟩
          have h0_le : (G' ⟨0, by omega⟩).card ≤ 2 ^ (y - 1) + 1 := by
            have hsub' : G' ⟨0, by omega⟩ ⊆ insert {x0} (Finset.univ.erase x0).powerset := by
              intro A hA
              by_cases hx0A : x0 ∈ A
              · refine Finset.mem_insert.mpr (Or.inl ?_)
                apply Finset.Subset.antisymm _ (Finset.singleton_subset_iff.mpr hx0A)
                intro z hzA
                simp only [Finset.mem_singleton]
                by_contra hzx0
                have hpair : ({x0, z} : Finset (Fin y)) ∈ G' ⟨0, by omega⟩ :=
                  hG'd _ A hA {x0, z} (by
                    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                    rcases hw with rfl | rfl <;> assumption)
                have hx0z : x0 < z := by
                  change 0 < z.val
                  have : z.val ≠ 0 := fun h => hzx0 (Fin.ext h)
                  omega
                exact hno0l (shifted_pair_of_le (hG'sh _) hx0z
                  (show x0 < xl by change 0 < y - 1; omega) le_rfl
                  (show z.val ≤ y - 1 by omega) hpair)
              · exact Finset.mem_insert_of_mem (Finset.mem_powerset.mpr fun w hw =>
                  Finset.mem_erase.mpr ⟨fun h => hx0A (h ▸ hw), Finset.mem_univ w⟩)
            calc (G' ⟨0, by omega⟩).card ≤ (insert {x0} (Finset.univ.erase x0).powerset).card :=
                  Finset.card_le_card hsub'
              _ ≤ (Finset.univ.erase x0).powerset.card + 1 := Finset.card_insert_le _ _
              _ = 2 ^ (y - 1) + 1 := by
                  rw [Finset.card_powerset, Finset.card_erase_of_mem (Finset.mem_univ x0),
                      Finset.card_univ, Fintype.card_fin]
          let M := Finset.univ.erase x0
          have hM_card : M.card = y - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ x0), Finset.card_univ, Fintype.card_fin]
          let GR : Fin (r - 1) → Family y := fun i => G' ⟨i.val + 1, by omega⟩
          have hGR_sub : ∀ i, GR i ⊆ M.powerset := by
            intro i A hA
            refine Finset.mem_powerset.mpr fun w hw => Finset.mem_erase.mpr ⟨?_, Finset.mem_univ w⟩
            intro hwx0; subst hwx0
            exact hnox0 ⟨i.val + 1, by omega⟩ (by dsimp; omega)
              (hG'd _ A hA {x0} (Finset.singleton_subset_iff.mpr hw))
          have hGR_cu : ∀ f : Fin (r - 1) → Finset (Fin y),
              (∀ i, f i ∈ GR i) → Finset.univ.biUnion f ≠ M := by
            intro f hf heq
            let g : Fin r → Finset (Fin y) := fun k =>
              if hk : k.val = 0 then {x0} else f ⟨k.val - 1, by omega⟩
            have hg : ∀ k, g k ∈ G' k := by
              intro k; dsimp [g]; split_ifs with h0
              · have : k = ⟨0, by omega⟩ := Fin.ext h0
                rw [this]; exact singleton_mem_of_covering (hG'd _) hG'cov x0
              · have hfm := hf ⟨k.val - 1, by omega⟩
                dsimp [GR] at hfm
                have hek : (⟨k.val - 1 + 1, by omega⟩ : Fin r) = k := Fin.ext (by dsimp; omega)
                rwa [hek] at hfm
            apply hG'cu g hg
            apply Finset.Subset.antisymm (Finset.subset_univ _)
            intro w _
            by_cases hwx0 : w = x0
            · subst hwx0; exact Finset.mem_biUnion.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, by simp [g]⟩
            · have hwM : w ∈ M := Finset.mem_erase.mpr ⟨hwx0, Finset.mem_univ w⟩
              have hwU : w ∈ Finset.univ.biUnion f := heq ▸ hwM
              rcases Finset.mem_biUnion.mp hwU with ⟨i, _, hwi⟩
              refine Finset.mem_biUnion.mpr ⟨⟨i.val + 1, by omega⟩, Finset.mem_univ _, ?_⟩
              simpa [g] using hwi
          have hGR_sum := cross_union_tuple_sum_bound (by omega : 2 ≤ r - 1) M GR
            (fun i => hG'ne _) hGR_sub hGR_cu
          rw [hM_card] at hGR_sum
          have hsplit : ∑ k : Fin r, (G' k).card =
              (G' ⟨0, by omega⟩).card + ∑ i : Fin (r - 1), (GR i).card := by
            let k0 : Fin r := ⟨0, by omega⟩
            have he : ∑ k ∈ Finset.univ.erase k0, (G' k).card + (G' k0).card = ∑ k : Fin r, (G' k).card :=
              Finset.sum_erase_add Finset.univ (fun k => (G' k).card) (Finset.mem_univ k0)
            have hbij : ∑ k ∈ Finset.univ.erase k0, (G' k).card =
                ∑ i : Fin (r - 1), (GR i).card := by
              refine Finset.sum_bij (fun k hk => ⟨k.val - 1, by
                have hne : k.val ≠ 0 := fun h => Finset.ne_of_mem_erase hk (Fin.ext h)
                omega⟩) ?_ ?_ ?_ ?_
              · intro _ _; exact Finset.mem_univ _
              · intro k1 hk1 k2 hk2 hEq
                have h1 : k1.val ≠ 0 := fun h => Finset.ne_of_mem_erase hk1 (Fin.ext h)
                have h2 : k2.val ≠ 0 := fun h => Finset.ne_of_mem_erase hk2 (Fin.ext h)
                have := congrArg Fin.val hEq; dsimp at this
                exact Fin.ext (by omega)
              · intro i _
                refine ⟨⟨i.val + 1, by omega⟩, Finset.mem_erase.mpr ⟨by
                  intro h; have := congrArg Fin.val h; exact absurd this (Nat.succ_ne_zero _), Finset.mem_univ _⟩, ?_⟩
                rfl
              · intro k hk
                have h1 : k.val ≠ 0 := fun h => Finset.ne_of_mem_erase hk (Fin.ext h)
                dsimp [GR]
                exact congrArg (fun x => (G' x).card) (Fin.ext (by dsimp; omega))
            rw [← he, hbij, Nat.add_comm]
          have hpow : 2 ^ y = 2 * 2 ^ (y - 1) := by
            conv_lhs => rw [show y = (y - 1) + 1 by omega, pow_succ]
            omega
          have htot : (r + 1) * 2 ^ y + 4 ≤ (r + 2) * 2 ^ y := by
            rw [show (r + 2) * 2 ^ y = (r + 1) * 2 ^ y + 2 ^ y by rw [show r + 2 = (r + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]]
            omega
          have hGR_4 : 4 * ∑ i : Fin (r - 1), (GR i).card ≤ (r - 1) * 2 ^ y := by
            calc 4 * ∑ i : Fin (r - 1), (GR i).card
                = 2 * (2 * ∑ i : Fin (r - 1), (GR i).card) := by omega
              _ ≤ 2 * ((r - 1) * 2 ^ (y - 1)) := Nat.mul_le_mul_left 2 hGR_sum
              _ = (r - 1) * (2 * 2 ^ (y - 1)) := by
                  rw [← Nat.mul_assoc, Nat.mul_comm 2 (r - 1), Nat.mul_assoc]
              _ = (r - 1) * 2 ^ y := by rw [← hpow]
          have h0_4 : 4 * (G' ⟨0, by omega⟩).card ≤ 2 * 2 ^ y + 4 := by omega
          have hsum_add : 2 * 2 ^ y + (r - 1) * 2 ^ y = (r + 1) * 2 ^ y := by
            rw [← Nat.add_mul]; congr 1; omega
          omega
        · -- Branch 3: split on xl = Fin.last (y - 1)
          have hxl_all : ∀ k : Fin r, ({xl} : Finset (Fin y)) ∈ G' k := by
            intro k
            by_cases hk0 : k.val = 0
            · have : k = ⟨0, by omega⟩ := Fin.ext hk0
              rw [this]; exact singleton_mem_of_covering (hG'd _) hG'cov xl
            · exact hb1 k hk0
          let emb : Fin (y - 1) → Fin y := fun u => ⟨u.val, by omega⟩
          let Gin : Fin r → Family (y - 1) := fun k =>
            Finset.univ.powerset.filter fun S => insert xl (S.image emb) ∈ G' k
          let Gout : Fin r → Family (y - 1) := fun k =>
            Finset.univ.powerset.filter fun S => S.image emb ∈ G' k
          have hcard_split : ∀ k : Fin r, (G' k).card = (Gin k).card + (Gout k).card :=
            fun k => split_last_card (by omega) (G' k)
          have hGin_d : ∀ k, IsDownSet (Gin k) := by
            intro k A hA B hBA
            refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ B), ?_⟩
            exact hG'd k _ (Finset.mem_filter.mp hA).2 _ (Finset.insert_subset_insert xl (Finset.image_subset_image hBA))
          have hGout_d : ∀ k, IsDownSet (Gout k) := by
            intro k A hA B hBA
            refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ B), ?_⟩
            exact hG'd k _ (Finset.mem_filter.mp hA).2 _ (Finset.image_subset_image hBA)
          have hGin_ne : ∀ k, (Gin k).Nonempty := fun k =>
            ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simpa using hxl_all k⟩⟩
          have hGout_ne : ∀ k, (Gout k).Nonempty := fun k =>
            ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by
              simpa using empty_mem_of_nonempty (hG'd k) (hG'ne k)⟩⟩
          let T1 : Fin r → Family (y - 1) := fun k => if k.val = 0 then Gin k else Gout k
          let T2 : Fin r → Family (y - 1) := fun k => if k.val = 0 then Gout k else Gin k
          have hT1_cu : ∀ f : Fin r → Finset (Fin (y - 1)),
              (∀ k, f k ∈ T1 k) → Finset.univ.biUnion f ≠ Finset.univ := by
            intro f hf heq
            let g : Fin r → Finset (Fin y) := fun k =>
              if k.val = 0 then insert xl ((f k).image emb) else (f k).image emb
            have hg : ∀ k, g k ∈ G' k := by
              intro k; have hfk := hf k; dsimp [T1] at hfk; dsimp [g]
              split_ifs at hfk ⊢ <;> exact (Finset.mem_filter.mp hfk).2
            apply hG'cu g hg
            apply Finset.Subset.antisymm (Finset.subset_univ _)
            intro w _
            by_cases hwx : w = xl
            · subst hwx
              exact Finset.mem_biUnion.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, by simp [g]⟩
            · have hlt : w.val < y - 1 := by
                have := w.isLt
                have : w.val ≠ y - 1 := fun h => hwx (Fin.ext h)
                omega
              have hwU : (⟨w.val, hlt⟩ : Fin (y - 1)) ∈ Finset.univ.biUnion f := heq ▸ Finset.mem_univ _
              rcases Finset.mem_biUnion.mp hwU with ⟨k, _, hwk⟩
              refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, ?_⟩
              dsimp [g]; split_ifs
              · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨w.val, hlt⟩, hwk, rfl⟩)
              · exact Finset.mem_image.mpr ⟨⟨w.val, hlt⟩, hwk, rfl⟩
          have hT2_cu : ∀ f : Fin r → Finset (Fin (y - 1)),
              (∀ k, f k ∈ T2 k) → Finset.univ.biUnion f ≠ Finset.univ := by
            intro f hf heq
            let g : Fin r → Finset (Fin y) := fun k =>
              if k.val = 0 then (f k).image emb else insert xl ((f k).image emb)
            have hg : ∀ k, g k ∈ G' k := by
              intro k; have hfk := hf k; dsimp [T2] at hfk; dsimp [g]
              split_ifs at hfk ⊢ <;> exact (Finset.mem_filter.mp hfk).2
            apply hG'cu g hg
            apply Finset.Subset.antisymm (Finset.subset_univ _)
            intro w _
            by_cases hwx : w = xl
            · subst hwx
              exact Finset.mem_biUnion.mpr ⟨⟨1, by omega⟩, Finset.mem_univ _, by simp [g]⟩
            · have hlt : w.val < y - 1 := by
                have := w.isLt
                have : w.val ≠ y - 1 := fun h => hwx (Fin.ext h)
                omega
              have hwU : (⟨w.val, hlt⟩ : Fin (y - 1)) ∈ Finset.univ.biUnion f := heq ▸ Finset.mem_univ _
              rcases Finset.mem_biUnion.mp hwU with ⟨k, _, hwk⟩
              refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, ?_⟩
              dsimp [g]; split_ifs
              · exact Finset.mem_image.mpr ⟨⟨w.val, hlt⟩, hwk, rfl⟩
              · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨w.val, hlt⟩, hwk, rfl⟩)
          have hT2_cov : covering (T2 ⟨0, by omega⟩) := by
            intro u
            refine ⟨{u}, ?_, Finset.mem_singleton_self u⟩
            dsimp [T2, Gout]
            refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
            simpa using singleton_mem_of_covering (hG'd _) hG'cov (emb u)
          have hB2 := ih r (y - 1) (by omega) hr (by omega) T2
            (fun k => by dsimp [T2]; split_ifs; exact hGout_d k; exact hGin_d k)
            (fun k => by dsimp [T2]; split_ifs; exact hGout_ne k; exact hGin_ne k)
            hT2_cov hT2_cu
          have hB1 : 4 * ∑ k : Fin r, (T1 k).card ≤ (r + 2) * 2 ^ (y - 1) := by
            by_cases h0l : ({x0, xl} : Finset (Fin y)) ∈ G' ⟨0, by omega⟩
            · have hT1_cov : covering (T1 ⟨0, by omega⟩) := by
                intro u
                refine ⟨{u}, ?_, Finset.mem_singleton_self u⟩
                dsimp [T1, Gin]
                refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
                have hpair := shifted_pair_of_le (hG'sh _) (show x0 < xl by change 0 < y - 1; omega)
                  (show emb u < xl by change u.val < y - 1; omega)
                  (show x0 ≤ emb u by change 0 ≤ u.val; omega) le_rfl h0l
                rw [Finset.pair_comm] at hpair
                simpa using hpair
              exact ih r (y - 1) (by omega) hr (by omega) T1
                (fun k => by dsimp [T1]; split_ifs; exact hGin_d k; exact hGout_d k)
                (fun k => by dsimp [T1]; split_ifs; exact hGin_ne k; exact hGout_ne k)
                hT1_cov hT1_cu
            · have hex_m : ∃ m : Fin r, m.val ≠ 0 ∧ ({x0} : Finset (Fin y)) ∈ G' m := by
                by_contra hall
                push Not at hall
                exact hb2 ⟨h0l, hall⟩
              rcases hex_m with ⟨m, hm0, hmx0⟩
              let sw := Equiv.swap (⟨0, by omega⟩ : Fin r) m
              let T1s : Fin r → Family (y - 1) := fun k => T1 (sw k)
              have hT1s_cov : covering (T1s ⟨0, by omega⟩) := by
                intro u
                refine ⟨{u}, ?_, Finset.mem_singleton_self u⟩
                have hsw0 : sw ⟨0, by omega⟩ = m := Equiv.swap_apply_left _ _
                dsimp [T1s]; rw [hsw0]; dsimp [T1]; rw [ite_eq_right hm0]
                refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
                simpa using singleton_mem_of_shifted (hG'sh m) (show x0 ≤ emb u by change 0 ≤ u.val; omega) hmx0
              have hT1s_cu : ∀ f : Fin r → Finset (Fin (y - 1)),
                  (∀ k, f k ∈ T1s k) → Finset.univ.biUnion f ≠ Finset.univ := by
                intro f hf heq
                let f' : Fin r → Finset (Fin (y - 1)) := fun k => f (sw k)
                have hf' : ∀ k, f' k ∈ T1 k := fun k => by
                  have := hf (sw k); dsimp [T1s, sw] at this; simpa using this
                apply hT1_cu f' hf'
                apply Finset.Subset.antisymm (Finset.subset_univ _)
                intro w _
                have hwU : w ∈ Finset.univ.biUnion f := heq ▸ Finset.mem_univ w
                rcases Finset.mem_biUnion.mp hwU with ⟨k, _, hwk⟩
                exact Finset.mem_biUnion.mpr ⟨sw k, Finset.mem_univ _, by simpa [f', sw] using hwk⟩
              have hres := ih r (y - 1) (by omega) hr (by omega) T1s
                (fun k => by dsimp [T1s, T1]; split_ifs; exact hGin_d _; exact hGout_d _)
                (fun k => by dsimp [T1s, T1]; split_ifs; exact hGin_ne _; exact hGout_ne _)
                hT1s_cov hT1s_cu
              have hsum_sw : ∑ k : Fin r, (T1s k).card = ∑ k : Fin r, (T1 k).card :=
                Equiv.sum_comp sw (fun k => (T1 k).card)
              rwa [hsum_sw] at hres
          have hsum_T : ∑ k : Fin r, (G' k).card = ∑ k : Fin r, (T1 k).card + ∑ k : Fin r, (T2 k).card := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hcard_split k]; dsimp [T1, T2]; split_ifs <;> omega
          have hpow : 2 ^ y = 2 ^ (y - 1) + 2 ^ (y - 1) := by
            conv_lhs => rw [show y = (y - 1) + 1 by omega, pow_succ]
            omega
          rw [hsum_T, hpow, Nat.mul_add, Nat.mul_add]
          omega

private lemma theorem14_i {r y : ℕ} (hr : 3 ≤ r) (hy : 2 ≤ y)
    (G : Fin r → Family y)
    (hd : ∀ k, IsDownSet (G k))
    (hne : ∀ k, (G k).Nonempty)
    (hc : covering (G ⟨0, by omega⟩))
    (hcu : ∀ f : Fin r → Finset (Fin y), (∀ k, f k ∈ G k) → Finset.univ.biUnion f ≠ Finset.univ) :
    4 * ∑ k : Fin r, (G k).card ≤ (r + 2) * 2 ^ y :=
  theorem14_i_aux (r + y) r y le_rfl hr hy G hd hne hc hcu


private lemma my_sum_union_le {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℕ) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  omega

private lemma my_sum_insert_le {α : Type*} [DecidableEq α] (a : α) (s : Finset α) (f : α → ℕ) :
    ∑ x ∈ insert a s, f x ≤ f a + ∑ x ∈ s, f x := by
  by_cases ha : a ∈ s
  · rw [Finset.insert_eq_of_mem ha]; omega
  · rw [Finset.sum_insert ha]

private lemma slice_card_sum_eq {n : ℕ} (T M : Finset (Fin n))
    (hdisj : Disjoint T M) (hcov : T ∪ M = Finset.univ)
    (H : Family n) :
    H.card = ∑ S ∈ T.powerset, (M.powerset.filter fun B => S ∪ B ∈ H).card := by
  have hpart : H.card = ∑ S ∈ T.powerset, (H.filter fun A => A ∩ T = S).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext A; simp only [Finset.mem_biUnion, Finset.mem_powerset, Finset.mem_filter]
      exact ⟨fun hA => ⟨A ∩ T, Finset.inter_subset_right, hA, rfl⟩,
             fun ⟨_, _, hA, _⟩ => hA⟩
    · intro S1 _ S2 _ hne
      exact Finset.disjoint_left.mpr fun A h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hpart]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hST : S ⊆ T := Finset.mem_powerset.mp hS
  refine Finset.card_bij (fun A _ => A ∩ M) ?_ ?_ ?_
  · intro A hA
    rcases Finset.mem_filter.mp hA with ⟨hAH, hAT⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, ?_⟩
    have heq : S ∪ (A ∩ M) = A := by
      rw [← hAT, ← Finset.inter_union_distrib_left, hcov, Finset.inter_univ]
    rwa [heq]
  · intro A1 h1 A2 h2 heq
    have h1T : A1 ∩ T = S := (Finset.mem_filter.mp h1).2
    have h2T : A2 ∩ T = S := (Finset.mem_filter.mp h2).2
    calc A1 = A1 ∩ (T ∪ M) := by rw [hcov, Finset.inter_univ]
      _ = (A1 ∩ T) ∪ (A1 ∩ M) := Finset.inter_union_distrib_left _ _ _
      _ = (A2 ∩ T) ∪ (A2 ∩ M) := by rw [h1T, h2T, heq]
      _ = A2 ∩ (T ∪ M) := (Finset.inter_union_distrib_left _ _ _).symm
      _ = A2 := by rw [hcov, Finset.inter_univ]
  · intro B hB
    rcases Finset.mem_filter.mp hB with ⟨hBM, hSBH⟩
    have hBM' : B ⊆ M := Finset.mem_powerset.mp hBM
    have hdisj_BT : Disjoint B T := Finset.disjoint_of_subset_left hBM' hdisj.symm
    have hdisj_SM : Disjoint S M := Finset.disjoint_of_subset_left hST hdisj
    refine ⟨S ∪ B, Finset.mem_filter.mpr ⟨hSBH, ?_⟩, ?_⟩
    · rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hST,
          Finset.disjoint_iff_inter_eq_empty.mp hdisj_BT, Finset.union_empty]
    · rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hdisj_SM,
          Finset.empty_union, Finset.inter_eq_left.mpr hBM']

private lemma case_B0_bound {n r : ℕ} (hr : 3 ≤ r) (hn : r + 2 ≤ n) {H : Family n}
    (hd : IsDownSet H) (hc : covering H) (hu : unionDeficitAtLeast H r 1)
    (hsh : IsShifted H)
    (hpair : ({⟨r - 1, by omega⟩, ⟨r, by omega⟩} : Finset (Fin n)) ∈ H)
    (hno : ({⟨r - 2, by omega⟩, ⟨r, by omega⟩} : Finset (Fin n)) ∉ H) :
    2 ^ (r + 2) * H.card ≤ (r + 6) * 2 ^ n := by
  let T : Finset (Fin n) := Finset.univ.filter fun u => u.val < r + 1
  let M : Finset (Fin n) := Finset.univ \ T
  have hT_card : T.card = r + 1 := by
    have hinj : Set.InjOn Fin.val (T : Set (Fin n)) := fun _ _ _ _ h => Fin.ext h
    have heq : T.image Fin.val = Finset.range (r + 1) := by
      ext m; simp only [Finset.mem_image, T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      exact ⟨fun ⟨u, hu, hEq⟩ => hEq ▸ hu, fun hm => ⟨⟨m, by omega⟩, hm, rfl⟩⟩
    rw [← Finset.card_image_of_injOn hinj, heq, Finset.card_range]
  have hM_card : M.card = n - (r + 1) := by
    have := Finset.card_sdiff_of_subset (Finset.subset_univ T)
    simpa [M, Finset.card_univ, Fintype.card_fin, hT_card] using this
  have hdisj : Disjoint T M := disjoint_sdiff_self_right
  have hcov : T ∪ M = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ T)
  let sl : Finset (Fin n) → Finset (Finset (Fin n)) := fun S => M.powerset.filter fun B => S ∪ B ∈ H
  have hsum := slice_card_sum_eq T M hdisj hcov H
  let pR : Finset (Fin n) := {⟨r - 1, by omega⟩, ⟨r, by omega⟩}
  have hpR_T : pR ⊆ T := by
    intro u hu
    simp only [pR, Finset.mem_insert, Finset.mem_singleton] at hu
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hu with rfl | rfl <;> (dsimp; omega)
  have honly : ∀ S ∈ T.powerset, S.card ≥ 2 → S ≠ pR → sl S = ∅ := by
    intro S hST hS2 hSne
    refine Finset.eq_empty_iff_forall_notMem.mpr fun B hB => ?_
    have hSH : S ∈ H := hd _ (Finset.mem_filter.mp hB).2 S Finset.subset_union_left
    have hS_sub : S ⊆ T := Finset.mem_powerset.mp hST
    rcases Finset.one_lt_card.mp (by omega : 1 < S.card) with ⟨x, hxS, y, hyS, hxy⟩
    have hmem_pair : ({x, y} : Finset (Fin n)) ∈ H := hd S hSH {x, y} (by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption)
    have hxl : x.val ≤ r := by have := (Finset.mem_filter.mp (hS_sub hxS)).2; omega
    have hyl : y.val ≤ r := by have := (Finset.mem_filter.mp (hS_sub hyS)).2; omega
    by_cases hS3 : 3 ≤ S.card
    · exfalso
      obtain ⟨z1, hz1, z2, hz2, z3, hz3, h12, h13, h23⟩ := Finset.two_lt_card.mp (by omega : 2 < S.card)
      have hz_lt : ∀ z ∈ S, z.val ≤ r := fun z hz => by
        have := (Finset.mem_filter.mp (hS_sub hz)).2; omega
      have hpair_lt : ∀ u ∈ S, ∀ v ∈ S, u < v → u.val ≤ r - 2 → False := by
        intro u hu v hv huv hule
        have hup : ({u, v} : Finset (Fin n)) ∈ H := hd S hSH {u, v} (by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl <;> assumption)
        exact hno (shifted_pair_of_le hsh huv
          (show (⟨r - 2, by omega⟩ : Fin n) < ⟨r, by omega⟩ by change r - 2 < r; omega)
          hule (hz_lt v hv) hup)
      by_cases h1 : z1.val ≤ r - 2
      · rcases lt_or_gt_of_ne h12 with h | h
        · exact hpair_lt z1 hz1 z2 hz2 h h1
        · exact hpair_lt z2 hz2 z1 hz1 h (by have : z2.val < z1.val := h; omega)
      · by_cases h2 : z2.val ≤ r - 2
        · rcases lt_or_gt_of_ne h12 with h | h
          · exact hpair_lt z1 hz1 z2 hz2 h (by have : z1.val < z2.val := h; omega)
          · exact hpair_lt z2 hz2 z1 hz1 h h2
        · by_cases h3 : z3.val ≤ r - 2
          · rcases lt_or_gt_of_ne h13 with h | h
            · exact hpair_lt z1 hz1 z3 hz3 h (by have : z1.val < z3.val := h; omega)
            · exact hpair_lt z3 hz3 z1 hz1 h h3
          · have : z1.val = r - 1 ∨ z1.val = r := by have := hz_lt z1 hz1; omega
            have : z2.val = r - 1 ∨ z2.val = r := by have := hz_lt z2 hz2; omega
            have : z3.val = r - 1 ∨ z3.val = r := by have := hz_lt z3 hz3; omega
            have : z1.val ≠ z2.val := fun h => h12 (Fin.ext h)
            have : z1.val ≠ z3.val := fun h => h13 (Fin.ext h)
            have : z2.val ≠ z3.val := fun h => h23 (Fin.ext h)
            omega
    · have hS_eq : S = {x, y} := (Finset.eq_of_subset_of_card_le (by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption) (by rw [Finset.card_pair hxy]; omega)).symm
      have hbad : ∀ u v : Fin n, u < v → u.val ≤ r → v.val ≤ r → ({u, v} : Finset (Fin n)) ∈ H →
          ({u, v} : Finset (Fin n)) = pR := by
        intro u v huv hul hvl hmem
        by_cases hu_le : u.val ≤ r - 2
        · exact absurd (shifted_pair_of_le hsh huv
            (show (⟨r - 2, by omega⟩ : Fin n) < ⟨r, by omega⟩ by change r - 2 < r; omega)
            hu_le hvl hmem) hno
        · have huv_val : u.val < v.val := huv
          have hue : u.val = r - 1 := by omega
          have hve : v.val = r := by omega
          have hu' : u = ⟨r - 1, by omega⟩ := Fin.ext hue
          have hv' : v = ⟨r, by omega⟩ := Fin.ext hve
          rw [hu', hv']
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · exact hSne (hS_eq.trans (hbad x y hlt hxl hyl hmem_pair))
      · rw [Finset.pair_comm] at hmem_pair hS_eq
        exact hSne (hS_eq.trans (hbad y x hgt hyl hxl hmem_pair))
  let G : Fin r → Finset (Finset (Fin n)) := fun k =>
    if k.val < r - 1 then sl {⟨k.val, by omega⟩} else sl pR
  have hG_ne : ∀ k, (G k).Nonempty := by
    intro k; dsimp [G]; split_ifs with hlt
    · exact ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by
        simpa using singleton_mem_of_covering hd hc ⟨k.val, by omega⟩⟩⟩
    · exact ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by
        simpa [pR] using hpair⟩⟩
  have hG_sub : ∀ k, G k ⊆ M.powerset := by
    intro k; dsimp [G]; split_ifs <;> exact Finset.filter_subset _ _
  have hG_cu : ∀ f : Fin r → Finset (Fin n), (∀ k, f k ∈ G k) → Finset.univ.biUnion f ≠ M := by
    intro f hf heq
    let lift : Fin r → Finset (Fin n) := fun k =>
      (if k.val < r - 1 then {⟨k.val, by omega⟩} else pR) ∪ f k
    have hlift : ∀ k, lift k ∈ H := by
      intro k; have hfk := hf k; dsimp [G] at hfk; dsimp [lift]
      split_ifs at hfk ⊢ <;> exact (Finset.mem_filter.mp hfk).2
    have hbi : Finset.univ.biUnion lift = Finset.univ := by
      apply Finset.Subset.antisymm (Finset.subset_univ _)
      intro w _
      by_cases hwT : w ∈ T
      · have hwlt : w.val < r + 1 := (Finset.mem_filter.mp hwT).2
        by_cases hwl : w.val < r - 1
        · refine Finset.mem_biUnion.mpr ⟨⟨w.val, by omega⟩, Finset.mem_univ _, ?_⟩
          simp [lift, hwl]
        · refine Finset.mem_biUnion.mpr ⟨⟨r - 1, by omega⟩, Finset.mem_univ _, ?_⟩
          have hw_pR : w ∈ pR := by
            simp only [pR, Finset.mem_insert, Finset.mem_singleton]
            by_cases he : w.val = r - 1
            · exact Or.inl (Fin.ext (by dsimp; omega))
            · exact Or.inr (Fin.ext (by dsimp; omega))
          simp [lift, hw_pR]
      · have hwM : w ∈ M := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwT⟩
        have hwU : w ∈ Finset.univ.biUnion f := heq ▸ hwM
        rcases Finset.mem_biUnion.mp hwU with ⟨k, _, hwk⟩
        exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_union_right _ hwk⟩
    have hdef := hu lift hlift
    rw [hbi, Finset.card_univ, Fintype.card_fin] at hdef
    omega
  have hG_sum := cross_union_tuple_sum_bound (by omega : 2 ≤ r) M G hG_ne hG_sub hG_cu
  have hkeep_sub : T.powerset.filter (fun S => S.card ≤ 1 ∨ S = pR) ⊆
      ({∅, {⟨r - 1, by omega⟩}, {⟨r, by omega⟩}, pR} : Finset (Finset (Fin n))) ∪
      (Finset.range (r - 1)).image (fun m => if hm : m < r - 1 then ({⟨m, by omega⟩} : Finset (Fin n)) else ∅) := by
    intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hST, hcond⟩
    rcases hcond with h1 | rfl
    · by_cases h0 : S.card = 0
      · exact Finset.mem_union_left _ (by simp [Finset.card_eq_zero.mp h0])
      · rcases Finset.card_eq_one.mp (show S.card = 1 by omega) with ⟨x, rfl⟩
        have hxlt : x.val < r + 1 := (Finset.mem_filter.mp (Finset.mem_powerset.mp hST (Finset.mem_singleton_self x))).2
        by_cases hxl : x.val < r - 1
        · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x.val, Finset.mem_range.mpr hxl, ?_⟩)
          simp [hxl]
        · refine Finset.mem_union_left _ ?_
          simp only [Finset.mem_insert, Finset.mem_singleton]
          by_cases he : x.val = r - 1
          · exact Or.inr (Or.inl (by congr 1; exact Fin.ext (by dsimp; omega)))
          · exact Or.inr (Or.inr (Or.inl (by congr 1; exact Fin.ext (by dsimp; omega))))
    · exact Finset.mem_union_left _ (by simp)
  have hH_le : H.card ≤ (sl ∅).card + (sl {⟨r - 1, by omega⟩}).card +
      (sl {⟨r, by omega⟩}).card + ∑ k : Fin r, (G k).card := by
    have h1 : H.card = ∑ S ∈ T.powerset.filter (fun S => S.card ≤ 1 ∨ S = pR), (sl S).card := by
      rw [hsum]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun S hST hnot => ?_
      have hcond : ¬ (S.card ≤ 1 ∨ S = pR) := fun hc => hnot (Finset.mem_filter.mpr ⟨hST, hc⟩)
      push Not at hcond
      rw [honly S hST (by omega) hcond.2, Finset.card_empty]
    let sA : Finset (Finset (Fin n)) := {∅, {⟨r - 1, by omega⟩}, {⟨r, by omega⟩}, pR}
    let sB : Finset (Finset (Fin n)) :=
      (Finset.range (r - 1)).image (fun m => if hm : m < r - 1 then ({⟨m, by omega⟩} : Finset (Fin n)) else ∅)
    have h2 : ∑ S ∈ T.powerset.filter (fun S => S.card ≤ 1 ∨ S = pR), (sl S).card ≤
        ∑ S ∈ sA ∪ sB, (sl S).card :=
      Finset.sum_le_sum_of_subset_of_nonneg hkeep_sub fun _ _ _ => Nat.zero_le _
    have h3 : ∑ S ∈ sA ∪ sB, (sl S).card ≤ ∑ S ∈ sA, (sl S).card + ∑ S ∈ sB, (sl S).card :=
      my_sum_union_le _ _ _
    have h4 : ∑ S ∈ sA, (sl S).card ≤
        (sl ∅).card + (sl {⟨r - 1, by omega⟩}).card + (sl {⟨r, by omega⟩}).card + (sl pR).card := by
      have ha : ∑ S ∈ insert (∅ : Finset (Fin n)) {{⟨r - 1, by omega⟩}, {⟨r, by omega⟩}, pR}, (sl S).card ≤
          (sl ∅).card + ∑ S ∈ ({{⟨r - 1, by omega⟩}, {⟨r, by omega⟩}, pR} : Finset (Finset (Fin n))), (sl S).card :=
        my_sum_insert_le _ _ _
      have hb : ∑ S ∈ insert ({⟨r - 1, by omega⟩} : Finset (Fin n)) {{⟨r, by omega⟩}, pR}, (sl S).card ≤
          (sl {⟨r - 1, by omega⟩}).card + ∑ S ∈ ({{⟨r, by omega⟩}, pR} : Finset (Finset (Fin n))), (sl S).card :=
        my_sum_insert_le _ _ _
      have hc : ∑ S ∈ insert ({⟨r, by omega⟩} : Finset (Fin n)) {pR}, (sl S).card ≤
          (sl {⟨r, by omega⟩}).card + (sl pR).card := by
        simpa using my_sum_insert_le ({⟨r, by omega⟩} : Finset (Fin n)) {pR} (fun S => (sl S).card)
      dsimp [sA]; omega
    have h5 : ∑ S ∈ sB, (sl S).card ≤ ∑ m ∈ Finset.range (r - 1),
        (sl (if hm : m < r - 1 then ({⟨m, by omega⟩} : Finset (Fin n)) else ∅)).card :=
      Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _
    have h6 : ∑ k : Fin r, (G k).card =
        ∑ m ∈ Finset.range (r - 1),
          (sl (if hm : m < r - 1 then ({⟨m, by omega⟩} : Finset (Fin n)) else ∅)).card + (sl pR).card := by
      let kl : Fin r := ⟨r - 1, by omega⟩
      have hsp := (Finset.sum_erase_add Finset.univ (fun k => (G k).card) (Finset.mem_univ kl)).symm
      rw [hsp]
      have hkl : (G kl).card = (sl pR).card := by dsimp [G, kl]; simp
      rw [hkl]
      congr 1
      refine Finset.sum_bij (fun k _ => k.val) ?_ ?_ ?_ ?_
      · intro k hk
        have : k.val ≠ r - 1 := fun h => Finset.ne_of_mem_erase hk (Fin.ext h)
        exact Finset.mem_range.mpr (by omega)
      · intro k1 _ k2 _ h; exact Fin.ext h
      · intro m hm
        have hlt : m < r - 1 := Finset.mem_range.mp hm
        exact ⟨⟨m, by omega⟩, Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; dsimp [kl] at this; omega,
          Finset.mem_univ _⟩, rfl⟩
      · intro k hk
        have hlt : k.val < r - 1 := by
          have : k.val ≠ r - 1 := fun h => Finset.ne_of_mem_erase hk (Fin.ext h)
          omega
        dsimp [G]; simp [hlt]
    omega
  have hsl_le : ∀ S, (sl S).card ≤ 2 ^ M.card := fun S => by
    have hsub : sl S ⊆ M.powerset := Finset.filter_subset _ _
    have := Finset.card_le_card hsub
    rwa [Finset.card_powerset] at this
  have h2H : 2 * H.card ≤ (r + 6) * 2 ^ M.card := by
    have h0 := hsl_le ∅
    have h1 := hsl_le {⟨r - 1, by omega⟩}
    have h2 := hsl_le {⟨r, by omega⟩}
    have htot : 6 * 2 ^ M.card + r * 2 ^ M.card = (r + 6) * 2 ^ M.card := by
      rw [← Nat.add_mul]; congr 1; omega
    omega
  calc 2 ^ (r + 2) * H.card = 2 ^ (r + 1) * (2 * H.card) := by
        rw [← Nat.mul_assoc, show 2 ^ (r + 1) * 2 = 2 ^ (r + 2) by rw [← pow_succ]]
    _ ≤ 2 ^ (r + 1) * ((r + 6) * 2 ^ M.card) := Nat.mul_le_mul_left _ h2H
    _ = (r + 6) * (2 ^ (r + 1) * 2 ^ M.card) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ (r + 1)) (r + 6), Nat.mul_assoc]
    _ = (r + 6) * 2 ^ (r + 1 + M.card) := by rw [← pow_add]
    _ = (r + 6) * 2 ^ n := by rw [hM_card, show r + 1 + (n - (r + 1)) = n by omega]

private lemma case_B1_bound {n r : ℕ} (hr : 3 ≤ r) (hn : r + 3 ≤ n) {H : Family n}
    (hd : IsDownSet H) (hc : covering H) (hu : unionDeficitAtLeast H r 1)
    (hsh : IsShifted H)
    (hpair : ({⟨r - 1, by omega⟩, ⟨r, by omega⟩} : Finset (Fin n)) ∈ H)
    (hno0 : ({⟨0, by omega⟩, ⟨r + 1, by omega⟩} : Finset (Fin n)) ∉ H)
    (ih : ∀ m k : ℕ, m < n → 1 ≤ m → 3 ≤ k → ∀ G : Family m,
      covering G → unionDeficitAtLeast G k 1 → noHole G (k + 1) →
      2 ^ (k + 2) * G.card ≤ (k + 6) * 2 ^ m) :
    2 ^ (r + 2) * H.card ≤ (r + 6) * 2 ^ n := by
  let x0 : Fin n := ⟨0, by omega⟩
  let emb : Fin (n - 1) → Fin n := fun u => ⟨u.val + 1, by omega⟩
  let H0 : Family (n - 1) := Finset.univ.powerset.filter fun S => S.image emb ∈ H
  let H1 : Family (n - 1) := Finset.univ.powerset.filter fun S => insert x0 (S.image emb) ∈ H
  have hsplit : H.card = H1.card + H0.card := by
    let A1 := H.filter fun B => x0 ∈ B
    let A0 := H.filter fun B => x0 ∉ B
    have hp : H.card = A1.card + A0.card := (Finset.card_filter_add_card_filter_not (s := H) (fun B => x0 ∈ B)).symm
    have h1 : A1.card = H1.card := by
      refine Finset.card_bij (fun B _ => Finset.univ.filter fun u : Fin (n - 1) => emb u ∈ B) ?_ ?_ ?_
      · intro B hB
        rcases Finset.mem_filter.mp hB with ⟨hBH, hx0B⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
        have heq : insert x0 ((Finset.univ.filter fun u : Fin (n - 1) => emb u ∈ B).image emb) = B := by
          ext w; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro (rfl | ⟨u, hu, rfl⟩); exact hx0B; exact hu
          · intro hw
            by_cases hw0 : w = x0
            · exact Or.inl hw0
            · have hpos : 0 < w.val := by
                have : w.val ≠ 0 := fun h => hw0 (Fin.ext h)
                omega
              exact Or.inr ⟨⟨w.val - 1, by omega⟩, by
                have : emb ⟨w.val - 1, by omega⟩ = w := Fin.ext (by dsimp [emb]; omega)
                rwa [this], Fin.ext (by dsimp [emb]; omega)⟩
        rwa [heq]
      · intro B1 hB1 B2 hB2 heq
        ext w
        by_cases hw0 : w = x0
        · subst hw0; simp [(Finset.mem_filter.mp hB1).2, (Finset.mem_filter.mp hB2).2]
        · have hpos : 0 < w.val := by
            have : w.val ≠ 0 := fun h => hw0 (Fin.ext h)
            omega
          have := Finset.ext_iff.mp heq ⟨w.val - 1, by omega⟩
          have hw_eq : emb ⟨w.val - 1, by omega⟩ = w := Fin.ext (by dsimp [emb]; omega)
          simpa [hw_eq] using this
      · intro S hS
        refine ⟨insert x0 (S.image emb), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hS).2, Finset.mem_insert_self _ _⟩, ?_⟩
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image]
        constructor
        · rintro (he | ⟨v, hv, hEq⟩)
          · exfalso; have := congrArg Fin.val he; dsimp [emb, x0] at this; omega
          · have : v = u := Fin.ext (by have := congrArg Fin.val hEq; dsimp [emb] at this; omega)
            rwa [← this]
        · intro hu; exact Or.inr ⟨u, hu, rfl⟩
    have h0 : A0.card = H0.card := by
      refine Finset.card_bij (fun B _ => Finset.univ.filter fun u : Fin (n - 1) => emb u ∈ B) ?_ ?_ ?_
      · intro B hB
        rcases Finset.mem_filter.mp hB with ⟨hBH, hx0B⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
        have heq : (Finset.univ.filter fun u : Fin (n - 1) => emb u ∈ B).image emb = B := by
          ext w; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨u, hu, rfl⟩; exact hu
          · intro hw
            have hpos : 0 < w.val := by
              have : w.val ≠ 0 := fun h => hx0B (by rwa [show x0 = w from Fin.ext h.symm])
              omega
            exact ⟨⟨w.val - 1, by omega⟩, by
              have : emb ⟨w.val - 1, by omega⟩ = w := Fin.ext (by dsimp [emb]; omega)
              rwa [this], Fin.ext (by dsimp [emb]; omega)⟩
        rwa [heq]
      · intro B1 hB1 B2 hB2 heq
        ext w
        by_cases hw0 : w = x0
        · subst hw0; simp [(Finset.mem_filter.mp hB1).2, (Finset.mem_filter.mp hB2).2]
        · have hpos : 0 < w.val := by
            have : w.val ≠ 0 := fun h => hw0 (Fin.ext h)
            omega
          have := Finset.ext_iff.mp heq ⟨w.val - 1, by omega⟩
          have hw_eq : emb ⟨w.val - 1, by omega⟩ = w := Fin.ext (by dsimp [emb]; omega)
          simpa [hw_eq] using this
      · intro S hS
        refine ⟨S.image emb, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hS).2, ?_⟩, ?_⟩
        · intro hmem; rcases Finset.mem_image.mp hmem with ⟨u, _, hEq⟩
          have := congrArg Fin.val hEq; dsimp [emb, x0] at this; omega
        · ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · rintro ⟨v, hv, hEq⟩
            have : v = u := Fin.ext (by have := congrArg Fin.val hEq; dsimp [emb] at this; omega)
            rwa [← this]
          · intro hu; exact ⟨u, hu, rfl⟩
    omega
  have hH1_le : H1.card ≤ 2 ^ (n - (r + 2)) := by
    let M : Finset (Fin (n - 1)) := Finset.univ.filter fun u => r + 1 ≤ u.val
    have hsub : H1 ⊆ M.powerset := by
      intro S hS
      have hSH : insert x0 (S.image emb) ∈ H := (Finset.mem_filter.mp hS).2
      refine Finset.mem_powerset.mpr fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩
      by_contra hlt
      have hp : ({x0, emb u} : Finset (Fin n)) ∈ H := hd _ hSH _ (by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨u, hu, rfl⟩))
      exact hno0 (shifted_pair_of_le hsh
        (show x0 < emb u by change 0 < u.val + 1; omega)
        (show x0 < ⟨r + 1, by omega⟩ by change 0 < r + 1; omega)
        le_rfl (show u.val + 1 ≤ r + 1 by omega) hp)
    have hM_card : M.card = n - (r + 2) := by
      have hinj : Set.InjOn (fun u : Fin (n - 1) => u.val - (r + 1)) (M : Set (Fin (n - 1))) := by
        intro u1 hu1 u2 hu2 heq
        have h1 : r + 1 ≤ u1.val := (Finset.mem_filter.mp hu1).2
        have h2 : r + 1 ≤ u2.val := (Finset.mem_filter.mp hu2).2
        dsimp at heq; exact Fin.ext (by omega)
      have heq : M.image (fun u : Fin (n - 1) => u.val - (r + 1)) = Finset.range (n - (r + 2)) := by
        ext m; simp only [Finset.mem_image, M, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
        constructor
        · rintro ⟨u, hu, rfl⟩; omega
        · intro hm; exact ⟨⟨m + (r + 1), by omega⟩, by dsimp; omega, by dsimp; omega⟩
      rw [← Finset.card_image_of_injOn hinj, heq, Finset.card_range]
    have hc1 := Finset.card_le_card hsub
    rwa [Finset.card_powerset, hM_card] at hc1
  have hH0_cov : covering H0 := fun u =>
    ⟨{u}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), by
      simpa using singleton_mem_of_covering hd hc (emb u)⟩, Finset.mem_singleton_self u⟩
  have hH0_d : IsDownSet H0 := fun A hA B hBA =>
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
      hd _ (Finset.mem_filter.mp hA).2 _ (Finset.image_subset_image hBA)⟩
  have hH0_sh : IsShifted H0 := by
    intro i j hij A hA hiA hjA
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
    have hAH : A.image emb ∈ H := (Finset.mem_filter.mp hA).2
    have hlt : emb i < emb j := by change i.val + 1 < j.val + 1; have : i.val < j.val := hij; omega
    have hi_in : emb i ∈ A.image emb := Finset.mem_image.mpr ⟨i, hiA, rfl⟩
    have hj_out : emb j ∉ A.image emb := by
      intro hmem; rcases Finset.mem_image.mp hmem with ⟨u, hu, heq⟩
      have : u = j := Fin.ext (by have := congrArg Fin.val heq; dsimp [emb] at this; omega)
      exact hjA (this ▸ hu)
    have hs := hsh (emb i) (emb j) hlt (A.image emb) hAH hi_in hj_out
    have heq_set : (insert j (A.erase i)).image emb = insert (emb j) ((A.image emb).erase (emb i)) := by
      ext w; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨u, rfl | ⟨hui, huA⟩, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨fun h => hui (Fin.ext (by have := congrArg Fin.val h; dsimp [emb] at this; omega)), u, huA, rfl⟩
      · rintro (rfl | ⟨hwi, u, huA, rfl⟩)
        · exact ⟨j, Or.inl rfl, rfl⟩
        · exact ⟨u, Or.inr ⟨fun h => hwi (by rw [h]), huA⟩, rfl⟩
    rwa [heq_set]
  have hH0_u : unionDeficitAtLeast H0 (r - 1) 1 := by
    intro f hf
    by_contra hlt
    push Not at hlt
    have hbi_eq : Finset.univ.biUnion f = Finset.univ :=
      Finset.eq_univ_of_card _ (by
        have hle' : (Finset.univ.biUnion f).card ≤ n - 1 := by
          calc (Finset.univ.biUnion f).card ≤ (Finset.univ : Finset (Fin (n - 1))).card := Finset.card_le_univ _
            _ = n - 1 := by rw [Finset.card_univ, Fintype.card_fin]
        rw [Fintype.card_fin]; omega)
    let g : Fin r → Finset (Fin n) := fun k =>
      if hk : k.val = 0 then {x0} else (f ⟨k.val - 1, by omega⟩).image emb
    have hg : ∀ k, g k ∈ H := by
      intro k; dsimp [g]; split_ifs with h0
      · exact singleton_mem_of_covering hd hc x0
      · exact (Finset.mem_filter.mp (hf ⟨k.val - 1, by omega⟩)).2
    have hbi_g : Finset.univ.biUnion g = Finset.univ := by
      apply Finset.Subset.antisymm (Finset.subset_univ _)
      intro w _
      by_cases hw0 : w = x0
      · subst hw0; exact Finset.mem_biUnion.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, by simp [g]⟩
      · have hpos : 0 < w.val := by
          have : w.val ≠ 0 := fun h => hw0 (Fin.ext h)
          omega
        have hwU : (⟨w.val - 1, by omega⟩ : Fin (n - 1)) ∈ Finset.univ.biUnion f := hbi_eq ▸ Finset.mem_univ _
        rcases Finset.mem_biUnion.mp hwU with ⟨i, _, hwi⟩
        refine Finset.mem_biUnion.mpr ⟨⟨i.val + 1, by omega⟩, Finset.mem_univ _, ?_⟩
        simp only [g, Nat.add_eq_zero_iff, one_ne_zero, and_false, dite_false, Nat.add_sub_cancel]
        exact Finset.mem_image.mpr ⟨⟨w.val - 1, by omega⟩, hwi, Fin.ext (by dsimp [emb]; omega)⟩
    have hdef := hu g hg
    rw [hbi_g, Finset.card_univ, Fintype.card_fin] at hdef
    omega
  have hH0_bound : 2 ^ (r + 2) * H0.card ≤ (r + 5) * 2 ^ n := by
    by_cases hr3 : r = 3
    · subst hr3
      have h2 := two_wise_union_bound H0 hH0_u
      have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
        omega
      calc 2 ^ (3 + 2) * H0.card = 16 * (2 * H0.card) := by omega
        _ ≤ 16 * 2 ^ (n - 1) := Nat.mul_le_mul_left 16 h2
        _ = (3 + 5) * (2 * 2 ^ (n - 1)) := by omega
        _ = (3 + 5) * 2 ^ n := by rw [← hpow]
    · have hr4 : 4 ≤ r := by omega
      have hpair0 : ({⟨(r - 1 + 1) - 2, by omega⟩, ⟨(r - 1 + 1) - 1, by omega⟩} : Finset (Fin (n - 1))) ∈ H0 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
        have heq_p : ({⟨(r - 1 + 1) - 2, by omega⟩, ⟨(r - 1 + 1) - 1, by omega⟩} : Finset (Fin (n - 1))).image emb =
            {⟨r - 1, by omega⟩, ⟨r, by omega⟩} := by
          ext w; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨u, rfl | rfl, rfl⟩
            · exact Or.inl (Fin.ext (by change (r - 1 + 1) - 2 + 1 = r - 1; omega))
            · exact Or.inr (Fin.ext (by change (r - 1 + 1) - 1 + 1 = r; omega))
          · rintro (rfl | rfl)
            · exact ⟨⟨(r - 1 + 1) - 2, by omega⟩, Or.inl rfl, Fin.ext (by change (r - 1 + 1) - 2 + 1 = r - 1; omega)⟩
            · exact ⟨⟨(r - 1 + 1) - 1, by omega⟩, Or.inr rfl, Fin.ext (by change (r - 1 + 1) - 1 + 1 = r; omega)⟩
        rw [heq_p]; exact hpair
      have hnh : noHole H0 (r - 1 + 1) :=
        noHole_of_shifted_pair (by omega) (by omega) hH0_sh hpair0
      have hres := ih (n - 1) (r - 1) (by omega) (by omega) (by omega) H0 hH0_cov hH0_u hnh
      have hpow1 : 2 ^ (r + 2) = 2 * 2 ^ (r - 1 + 2) := by
        rw [show r + 2 = (r - 1 + 2) + 1 by omega, pow_succ]; omega
      have hpow2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
        omega
      calc 2 ^ (r + 2) * H0.card = 2 * (2 ^ (r - 1 + 2) * H0.card) := by rw [hpow1, Nat.mul_assoc]
        _ ≤ 2 * ((r - 1 + 6) * 2 ^ (n - 1)) := Nat.mul_le_mul_left 2 hres
        _ = (r + 5) * (2 * 2 ^ (n - 1)) := by
            rw [show r - 1 + 6 = r + 5 by omega, ← Nat.mul_assoc, Nat.mul_comm 2 (r + 5), Nat.mul_assoc]
        _ = (r + 5) * 2 ^ n := by rw [← hpow2]
  have hH1_bound : 2 ^ (r + 2) * H1.card ≤ 2 ^ n := by
    calc 2 ^ (r + 2) * H1.card ≤ 2 ^ (r + 2) * 2 ^ (n - (r + 2)) := Nat.mul_le_mul_left _ hH1_le
      _ = 2 ^ (r + 2 + (n - (r + 2))) := by rw [← pow_add]
      _ = 2 ^ n := by rw [show r + 2 + (n - (r + 2)) = n by omega]
  rw [hsplit, Nat.mul_add, show (r + 6) * 2 ^ n = 2 ^ n + (r + 5) * 2 ^ n by
    rw [show r + 6 = 1 + (r + 5) by omega, Nat.add_mul, Nat.one_mul]]
  exact Nat.add_le_add hH1_bound hH0_bound

private lemma case_B2_bound {n r : ℕ} (hr : 3 ≤ r) (hn : r + 3 ≤ n) {H : Family n}
    (hd : IsDownSet H) (hc : covering H) (hu : unionDeficitAtLeast H r 1)
    (hsh : IsShifted H)
    (hpair : ({⟨r - 1, by omega⟩, ⟨r, by omega⟩} : Finset (Fin n)) ∈ H)
    (hp_r2r : ({⟨r - 2, by omega⟩, ⟨r, by omega⟩} : Finset (Fin n)) ∈ H)
    (hno_r2r1 : ({⟨r - 2, by omega⟩, ⟨r - 1, by omega⟩} : Finset (Fin n)) ∉ H)
    (hp_0r1 : ({⟨0, by omega⟩, ⟨r + 1, by omega⟩} : Finset (Fin n)) ∈ H) :
    2 ^ (r + 2) * H.card ≤ (r + 6) * 2 ^ n := by
  by_cases hn3 : n = r + 3
  · exfalso
    have hp_1r2 : ({⟨1, by omega⟩, ⟨r + 2, by omega⟩} : Finset (Fin n)) ∈ H :=
      shifted_pair_of_le hsh
        (show (⟨0, by omega⟩ : Fin n) < ⟨r + 1, by omega⟩ by change 0 < r + 1; omega)
        (show (⟨1, by omega⟩ : Fin n) < ⟨r + 2, by omega⟩ by change 1 < r + 2; omega)
        (by change 0 ≤ 1; omega) (by change r + 1 ≤ r + 2; omega) hp_0r1
    let f : Fin r → Finset (Fin n) := fun k =>
      if k.val = 0 then {⟨0, by omega⟩, ⟨r + 1, by omega⟩}
      else if k.val = 1 then {⟨1, by omega⟩, ⟨r + 2, by omega⟩}
      else if k.val = r - 1 then {⟨r - 1, by omega⟩, ⟨r, by omega⟩}
      else {⟨k.val, by omega⟩}
    have hf : ∀ k, f k ∈ H := by
      intro k; dsimp [f]; split_ifs
      · exact hp_0r1
      · exact hp_1r2
      · exact hpair
      · exact singleton_mem_of_covering hd hc _
    have hbi : Finset.univ.biUnion f = Finset.univ := by
      apply Finset.Subset.antisymm (Finset.subset_univ _)
      intro w _
      by_cases hw0 : w.val = 0
      · exact Finset.mem_biUnion.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, by
          simp [f, show w = ⟨0, by omega⟩ from Fin.ext hw0]⟩
      · by_cases hw1 : w.val = 1
        · exact Finset.mem_biUnion.mpr ⟨⟨1, by omega⟩, Finset.mem_univ _, by
            simp [f, show w = ⟨1, by omega⟩ from Fin.ext hw1]⟩
        · by_cases hwl : w.val < r - 1
          · exact Finset.mem_biUnion.mpr ⟨⟨w.val, by omega⟩, Finset.mem_univ _, by
              simp [f, hw0, hw1, show w.val ≠ r - 1 by omega]⟩
          · by_cases hwr : w.val = r - 1 ∨ w.val = r
            · refine Finset.mem_biUnion.mpr ⟨⟨r - 1, by omega⟩, Finset.mem_univ _, ?_⟩
              simp only [f, show r - 1 ≠ 0 by omega, show r - 1 ≠ 1 by omega, ite_false, ite_true,
                         Finset.mem_insert, Finset.mem_singleton]
              rcases hwr with h | h
              · exact Or.inl (Fin.ext h)
              · exact Or.inr (Fin.ext h)
            · by_cases hwr1 : w.val = r + 1
              · exact Finset.mem_biUnion.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, by
                  simp [f, show w = ⟨r + 1, by omega⟩ from Fin.ext hwr1]⟩
              · have hwr2 : w.val = r + 2 := by omega
                exact Finset.mem_biUnion.mpr ⟨⟨1, by omega⟩, Finset.mem_univ _, by
                  simp [f, show w = ⟨r + 2, by omega⟩ from Fin.ext hwr2]⟩
    have hdef := hu f hf
    rw [hbi, Finset.card_univ, Fintype.card_fin] at hdef
    omega
  · have hn4 : r + 4 ≤ n := by omega
    let y := n - (r + 1)
    have hy3 : 3 ≤ y := by omega
    let T : Finset (Fin n) := Finset.univ.filter fun u => u.val < r + 1
    let M : Finset (Fin n) := Finset.univ \ T
    have hT_card : T.card = r + 1 := by
      have hinj : Set.InjOn Fin.val (T : Set (Fin n)) := fun _ _ _ _ h => Fin.ext h
      have heq : T.image Fin.val = Finset.range (r + 1) := by
        ext m; simp only [Finset.mem_image, T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
        exact ⟨fun ⟨u, hu, hEq⟩ => hEq ▸ hu, fun hm => ⟨⟨m, by omega⟩, hm, rfl⟩⟩
      rw [← Finset.card_image_of_injOn hinj, heq, Finset.card_range]
    have hM_card : M.card = y := by
      have := Finset.card_sdiff_of_subset (Finset.subset_univ T)
      simpa [M, y, Finset.card_univ, Fintype.card_fin, hT_card] using this
    have hdisj : Disjoint T M := disjoint_sdiff_self_right
    have hcov : T ∪ M = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ T)
    let embM : Fin y → Fin n := fun u => ⟨u.val + (r + 1), by omega⟩
    let sl : Finset (Fin n) → Family y := fun S =>
      Finset.univ.powerset.filter fun B => S ∪ B.image embM ∈ H
    have hsl_card : ∀ S, (M.powerset.filter fun B => S ∪ B ∈ H).card = (sl S).card := by
      intro S
      refine Finset.card_bij (fun B _ => Finset.univ.filter fun u : Fin y => embM u ∈ B) ?_ ?_ ?_
      · intro B hB
        rcases Finset.mem_filter.mp hB with ⟨hBM, hSBH⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
        have heq : (Finset.univ.filter fun u : Fin y => embM u ∈ B).image embM = B := by
          ext w; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨u, hu, rfl⟩; exact hu
          · intro hw
            have hwM : w ∈ M := Finset.mem_powerset.mp hBM hw
            have hge : r + 1 ≤ w.val := by
              have := (Finset.mem_sdiff.mp hwM).2
              simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at this; exact this
            exact ⟨⟨w.val - (r + 1), by omega⟩, by
              have : embM ⟨w.val - (r + 1), by omega⟩ = w := Fin.ext (by dsimp [embM]; omega)
              rwa [this], Fin.ext (by dsimp [embM]; omega)⟩
        rwa [heq]
      · intro B1 h1 B2 h2 heq
        ext w
        by_cases hge : r + 1 ≤ w.val
        · have := Finset.ext_iff.mp heq ⟨w.val - (r + 1), by omega⟩
          have hw_eq : embM ⟨w.val - (r + 1), by omega⟩ = w := Fin.ext (by dsimp [embM]; omega)
          simpa [hw_eq] using this
        · have hnot1 : w ∉ B1 := fun hw => by
            have := (Finset.mem_sdiff.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp h1).1 hw)).2
            exact this (Finset.mem_filter.mpr ⟨Finset.mem_univ w, by omega⟩)
          have hnot2 : w ∉ B2 := fun hw => by
            have := (Finset.mem_sdiff.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp h2).1 hw)).2
            exact this (Finset.mem_filter.mpr ⟨Finset.mem_univ w, by omega⟩)
          simp [hnot1, hnot2]
      · intro B hB
        refine ⟨B.image embM, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun w hw => by
          rcases Finset.mem_image.mp hw with ⟨u, _, rfl⟩
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
            simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]; dsimp [embM]; omega⟩,
          (Finset.mem_filter.mp hB).2⟩, ?_⟩
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨v, hv, hEq⟩
          have : v = u := Fin.ext (by have := congrArg Fin.val hEq; dsimp [embM] at this; omega)
          rwa [← this]
        · intro hu; exact ⟨u, hu, rfl⟩
    let xr : Fin n := ⟨r, by omega⟩
    let Hi : Fin r → Family y := fun i => sl {⟨i.val, by omega⟩}
    let Ki : Fin r → Family y := fun i => sl {⟨i.val, by omega⟩, xr}
    have hHi_d : ∀ i, IsDownSet (Hi i) := fun i A hA B hBA =>
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
        hd _ (Finset.mem_filter.mp hA).2 _ (Finset.union_subset_union_right (Finset.image_subset_image hBA))⟩
    have hKi_d : ∀ i, IsDownSet (Ki i) := fun i A hA B hBA =>
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
        hd _ (Finset.mem_filter.mp hA).2 _ (Finset.union_subset_union_right (Finset.image_subset_image hBA))⟩
    have hHi_cov : ∀ i : Fin r, covering (Hi i) := by
      intro i u
      refine ⟨{u}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩, Finset.mem_singleton_self u⟩
      have hp := shifted_pair_of_le hsh
        (show (⟨0, by omega⟩ : Fin n) < ⟨r + 1, by omega⟩ by change 0 < r + 1; omega)
        (show (⟨i.val, by omega⟩ : Fin n) < embM u by change i.val < u.val + (r + 1); omega)
        (by change 0 ≤ i.val; omega) (by change r + 1 ≤ u.val + (r + 1); omega) hp_0r1
      simpa using hp
    have hHi_ne : ∀ i : Fin r, (Hi i).Nonempty := fun i =>
      let ⟨A, hA, _⟩ := hHi_cov i ⟨0, by omega⟩; ⟨A, hA⟩
    have hKi_le_Hi : ∀ i : Fin r, (Ki i).card ≤ (Hi i).card := fun i =>
      Finset.card_le_card fun B hB =>
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
          hd _ (Finset.mem_filter.mp hB).2 _ (Finset.union_subset_union_left (by
            intro w hw; simp only [Finset.mem_singleton] at hw; subst hw; simp))⟩
    have honly : ∀ S ∈ T.powerset, S.card ≥ 2 → (∀ i : Fin r, S ≠ {⟨i.val, by omega⟩, xr}) → sl S = ∅ := by
      intro S hST hS2 hne_all
      refine Finset.eq_empty_iff_forall_notMem.mpr fun B hB => ?_
      have hSH : S ∈ H := hd _ (Finset.mem_filter.mp hB).2 S Finset.subset_union_left
      have hS_sub : S ⊆ T := Finset.mem_powerset.mp hST
      have hno_pair_lt : ∀ x ∈ S, ∀ y ∈ S, x < y → y.val < r → False := by
        intro x hx y hy hxy hyl
        have hup : ({x, y} : Finset (Fin n)) ∈ H := hd S hSH {x, y} (by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl <;> assumption)
        exact hno_r2r1 (shifted_pair_of_le hsh hxy
          (show (⟨r - 2, by omega⟩ : Fin n) < ⟨r - 1, by omega⟩ by change r - 2 < r - 1; omega)
          (by change x.val ≤ r - 2; have : x.val < y.val := hxy; omega) (by change y.val ≤ r - 1; omega) hup)
      have hxr_mem : xr ∈ S := by
        by_contra hnot
        rcases Finset.one_lt_card.mp (by omega : 1 < S.card) with ⟨x, hx, y, hy, hxy⟩
        have hxl : x.val < r := by
          have h1 : x.val < r + 1 := (Finset.mem_filter.mp (hS_sub hx)).2
          have h2 : x.val ≠ r := fun h => hnot (by rwa [show xr = x from Fin.ext h.symm])
          omega
        have hyl : y.val < r := by
          have h1 : y.val < r + 1 := (Finset.mem_filter.mp (hS_sub hy)).2
          have h2 : y.val ≠ r := fun h => hnot (by rwa [show xr = y from Fin.ext h.symm])
          omega
        rcases lt_or_gt_of_ne hxy with hlt | hgt
        · exact hno_pair_lt x hx y hy hlt hyl
        · exact hno_pair_lt y hy x hx hgt hxl
      have hcard2 : (S.erase xr).card = 1 := by
        have hge : 1 ≤ (S.erase xr).card := by rw [Finset.card_erase_of_mem hxr_mem]; omega
        by_contra hne1
        have hgt1 : 1 < (S.erase xr).card := by omega
        rcases Finset.one_lt_card.mp hgt1 with ⟨x, hx, y, hy, hxy⟩
        have hxS : x ∈ S := Finset.mem_of_mem_erase hx
        have hyS : y ∈ S := Finset.mem_of_mem_erase hy
        have hxl : x.val < r := by
          have h1 := (Finset.mem_filter.mp (hS_sub hxS)).2
          have h2 : x.val ≠ r := fun h => Finset.ne_of_mem_erase hx (Fin.ext h)
          omega
        have hyl : y.val < r := by
          have h1 := (Finset.mem_filter.mp (hS_sub hyS)).2
          have h2 : y.val ≠ r := fun h => Finset.ne_of_mem_erase hy (Fin.ext h)
          omega
        rcases lt_or_gt_of_ne hxy with hlt | hgt
        · exact hno_pair_lt x hxS y hyS hlt hyl
        · exact hno_pair_lt y hyS x hxS hgt hxl
      rcases Finset.card_eq_one.mp hcard2 with ⟨x, hx_eq⟩
      have hxS : x ∈ S := Finset.mem_of_mem_erase (by rw [hx_eq]; exact Finset.mem_singleton_self x)
      have hxl : x.val < r := by
        have h1 := (Finset.mem_filter.mp (hS_sub hxS)).2
        have h2 : x.val ≠ r := fun h =>
          Finset.ne_of_mem_erase (by rw [hx_eq]; exact Finset.mem_singleton_self x) (Fin.ext h)
        omega
      have hS_eq : S = {⟨x.val, by omega⟩, xr} := by
        have he : insert xr (S.erase xr) = S := Finset.insert_erase hxr_mem
        rw [← he, hx_eq, Finset.pair_comm]
      exact hne_all ⟨x.val, hxl⟩ hS_eq
    let I : Finset (Fin r) := Finset.univ.filter fun i => (Ki i).Nonempty
    have hI_ge2 : 2 ≤ I.card := by
      let i1 : Fin r := ⟨r - 2, by omega⟩
      let i2 : Fin r := ⟨r - 1, by omega⟩
      have hi1 : i1 ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨∅,
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simpa [i1, xr] using hp_r2r⟩⟩⟩
      have hi2 : i2 ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨∅,
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simpa [i2, xr] using hpair⟩⟩⟩
      have hne12 : i1 ≠ i2 := by intro h; have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
      have hsub2 : ({i1, i2} : Finset (Fin r)) ⊆ I := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      calc 2 = ({i1, i2} : Finset (Fin r)).card := (Finset.card_pair hne12).symm
        _ ≤ I.card := Finset.card_le_card hsub2
    have hT14 : ∀ i ∈ I, 4 * ((Ki i).card + ∑ j ∈ Finset.univ.erase i, (Hi j).card) ≤ (r + 2) * 2 ^ y := by
      intro i hiI
      have hex_j0 : ∃ j0 : Fin r, j0 ≠ i := by
        by_cases h0i : (⟨0, by omega⟩ : Fin r) = i
        · exact ⟨⟨1, by omega⟩, by intro h; have := congrArg Fin.val (h.trans h0i.symm); dsimp at this; omega⟩
        · exact ⟨⟨0, by omega⟩, h0i⟩
      rcases hex_j0 with ⟨j0, hj0i⟩
      let s1 : Equiv.Perm (Fin r) := Equiv.swap (⟨0, by omega⟩ : Fin r) j0
      let i' : Fin r := s1.symm i
      let s2 : Equiv.Perm (Fin r) := Equiv.swap (⟨1, by omega⟩ : Fin r) i'
      let e_map : Fin r ≃ Fin r := s2.trans s1
      have he0 : e_map ⟨0, by omega⟩ = j0 := by
        have h0ne1 : (⟨0, by omega⟩ : Fin r) ≠ ⟨1, by omega⟩ := by intro h; have := congrArg Fin.val h; dsimp at this; omega
        have h0nei' : (⟨0, by omega⟩ : Fin r) ≠ i' := by
          intro h
          have hs1 : s1 ⟨0, by omega⟩ = i := by rw [h]; exact s1.apply_symm_apply i
          dsimp [s1] at hs1; rw [Equiv.swap_apply_left] at hs1
          exact hj0i hs1
        dsimp [e_map, s2]; rw [Equiv.swap_apply_of_ne_of_ne h0ne1 h0nei']; dsimp [s1]; rw [Equiv.swap_apply_left]
      have he1 : e_map ⟨1, by omega⟩ = i := by
        dsimp [e_map, s2]; rw [Equiv.swap_apply_left]; exact s1.apply_symm_apply i
      let G' : Fin r → Family y := fun k => if k.val = 1 then Ki i else Hi (e_map k)
      have hG'_d : ∀ k, IsDownSet (G' k) := fun k => by
        dsimp [G']; split_ifs; exact hKi_d i; exact hHi_d _
      have hG'_ne : ∀ k, (G' k).Nonempty := fun k => by
        dsimp [G']; split_ifs; exact (Finset.mem_filter.mp hiI).2; exact hHi_ne _
      have hG'_cov : covering (G' ⟨0, by omega⟩) := by
        change covering (if (0 : ℕ) = 1 then Ki i else Hi (e_map ⟨0, by omega⟩))
        rw [ite_eq_right (by omega : ¬ (0 : ℕ) = 1), he0]; exact hHi_cov j0
      have hG'_cu : ∀ f : Fin r → Finset (Fin y), (∀ k, f k ∈ G' k) → Finset.univ.biUnion f ≠ Finset.univ := by
        intro f hf heq
        let lift : Fin r → Finset (Fin n) := fun k =>
          (if k.val = 1 then {⟨i.val, by omega⟩, xr} else {⟨(e_map k).val, by omega⟩}) ∪ (f k).image embM
        have hlift : ∀ k, lift k ∈ H := by
          intro k; have hfk := hf k; dsimp [G'] at hfk; dsimp [lift]
          split_ifs at hfk ⊢ <;> exact (Finset.mem_filter.mp hfk).2
        have hbi : Finset.univ.biUnion lift = Finset.univ := by
          apply Finset.Subset.antisymm (Finset.subset_univ _)
          intro w _
          by_cases hwl : w.val < r
          · let k := e_map.symm ⟨w.val, hwl⟩
            refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_union_left _ ?_⟩
            split_ifs with h1
            · have hk1 : k = ⟨1, by omega⟩ := Fin.ext h1
              have : (⟨w.val, hwl⟩ : Fin r) = i := by
                have := congrArg e_map hk1; dsimp [k] at this; rwa [e_map.apply_symm_apply, he1] at this
              have hwi : w = ⟨i.val, by omega⟩ := Fin.ext (show w.val = i.val from congrArg Fin.val this)
              simp [hwi]
            · rw [Finset.mem_singleton]; exact Fin.ext (by change w.val = (e_map (e_map.symm ⟨w.val, hwl⟩)).val; rw [e_map.apply_symm_apply])
          · by_cases hwr : w.val = r
            · refine Finset.mem_biUnion.mpr ⟨⟨1, by omega⟩, Finset.mem_univ _, Finset.mem_union_left _ ?_⟩
              simp [show w = xr from Fin.ext hwr]
            · have hge : r + 1 ≤ w.val := by omega
              have hwU : (⟨w.val - (r + 1), by omega⟩ : Fin y) ∈ Finset.univ.biUnion f := heq ▸ Finset.mem_univ _
              rcases Finset.mem_biUnion.mp hwU with ⟨k, _, hwk⟩
              refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_union_right _ ?_⟩
              exact Finset.mem_image.mpr ⟨⟨w.val - (r + 1), by omega⟩, hwk, Fin.ext (by dsimp [embM]; omega)⟩
        have hdef := hu lift hlift
        rw [hbi, Finset.card_univ, Fintype.card_fin] at hdef
        omega
      have hres := theorem14_i hr (by omega : 2 ≤ y) G' hG'_d hG'_ne hG'_cov hG'_cu
      have hsum_eq : ∑ k : Fin r, (G' k).card = (Ki i).card + ∑ j ∈ Finset.univ.erase i, (Hi j).card := by
        let k1 : Fin r := ⟨1, by omega⟩
        have hsp := (Finset.sum_erase_add Finset.univ (fun k => (G' k).card) (Finset.mem_univ k1)).symm
        rw [hsp, Nat.add_comm]
        have hk1 : (G' k1).card = (Ki i).card := by dsimp [G', k1]
        rw [hk1]
        congr 1
        refine Finset.sum_bij (fun k _ => e_map k) ?_ ?_ ?_ ?_
        · intro k hk
          refine Finset.mem_erase.mpr ⟨fun h => Finset.ne_of_mem_erase hk ?_, Finset.mem_univ _⟩
          exact e_map.injective (h.trans he1.symm)
        · intro k1 _ k2 _ h; exact e_map.injective h
        · intro j hj
          refine ⟨e_map.symm j, Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ _⟩, e_map.apply_symm_apply j⟩
          exact Finset.ne_of_mem_erase hj (by rw [← he1, show (⟨1, by omega⟩ : Fin r) = k1 from rfl, ← h, e_map.apply_symm_apply])
        · intro k hk
          have : k.val ≠ 1 := fun h => Finset.ne_of_mem_erase hk (Fin.ext h)
          dsimp [G']; simp [this]
      rwa [hsum_eq] at hres
    let SK := ∑ i ∈ I, (Ki i).card
    let S1 := ∑ i ∈ I, (Hi i).card
    let S0 := ∑ i ∈ Finset.univ \ I, (Hi i).card
    have hSK_le_S1 : SK ≤ S1 := Finset.sum_le_sum fun i _ => hKi_le_Hi i
    have hHi_tot : ∑ i : Fin r, (Hi i).card = S1 + S0 := by
      have := Finset.sum_sdiff (Finset.subset_univ I) (f := fun i => (Hi i).card)
      dsimp [S1, S0]; omega
    have hsum_T14 : 4 * (SK + (I.card - 1) * S1 + I.card * S0) ≤ I.card * ((r + 2) * 2 ^ y) := by
      have hs := Finset.sum_le_sum hT14
      have hrhs : ∑ _i ∈ I, (r + 2) * 2 ^ y = I.card * ((r + 2) * 2 ^ y) := by
        rw [Finset.sum_const, smul_eq_mul]
      have hlhs : ∑ i ∈ I, 4 * ((Ki i).card + ∑ j ∈ Finset.univ.erase i, (Hi j).card) =
          4 * (SK + (I.card - 1) * S1 + I.card * S0) := by
        rw [← Finset.mul_sum]
        congr 1
        have hstep : ∀ i ∈ I, ∑ j ∈ Finset.univ.erase i, (Hi j).card = S1 + S0 - (Hi i).card := by
          intro i _
          have := Finset.sum_erase_add Finset.univ (fun j => (Hi j).card) (Finset.mem_univ i)
          omega
        rw [Finset.sum_add_distrib, Finset.sum_congr rfl hstep]
        have hsum_er : ∑ i ∈ I, (S1 + S0 - (Hi i).card) + S1 = I.card * (S1 + S0) := by
          rw [← Finset.sum_add_distrib]
          have : ∑ i ∈ I, (S1 + S0 - (Hi i).card + (Hi i).card) = ∑ _i ∈ I, (S1 + S0) := by
            refine Finset.sum_congr rfl fun i hi => Nat.sub_add_cancel ?_
            have := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi (f := fun j => (Hi j).card)
            omega
          rw [this, Finset.sum_const, smul_eq_mul]
        have hmul_eq : I.card * (S1 + S0) = (I.card - 1) * S1 + S1 + I.card * S0 := by
          rw [Nat.mul_add]
          have : (I.card - 1) * S1 + S1 = I.card * S1 := by
            calc (I.card - 1) * S1 + S1 = (I.card - 1) * S1 + 1 * S1 := by rw [Nat.one_mul]
              _ = ((I.card - 1) + 1) * S1 := (Nat.add_mul _ _ _).symm
              _ = I.card * S1 := by rw [Nat.sub_add_cancel (by omega)]
          omega
        dsimp [SK]; omega
      rw [hlhs, hrhs] at hs; exact hs
    have havg : 2 * (SK + S1 + S0) ≤ (r + 2) * 2 ^ y := by
      have hm_le : I.card * (SK + S1 + S0) ≤ 2 * (SK + (I.card - 1) * S1 + I.card * S0) := by
        have hdiff : (I.card - 2) * (S1 - SK) + I.card * S0 + I.card * (SK + S1 + S0) =
            2 * (SK + (I.card - 1) * S1 + I.card * S0) := by
          have hm1 : (I.card - 2) * S1 + 2 * S1 = I.card * S1 := by
            rw [← Nat.add_mul, show I.card - 2 + 2 = I.card by omega]
          have hm2 : (I.card - 2) * SK + 2 * SK = I.card * SK := by
            rw [← Nat.add_mul, show I.card - 2 + 2 = I.card by omega]
          have hm3 : (I.card - 1) * S1 + S1 = I.card * S1 := by
            calc (I.card - 1) * S1 + S1 = (I.card - 1) * S1 + 1 * S1 := by rw [Nat.one_mul]
              _ = (I.card - 1 + 1) * S1 := (Nat.add_mul _ _ _).symm
              _ = I.card * S1 := by rw [Nat.sub_add_cancel (by omega)]
          rw [Nat.mul_sub_left_distrib, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
          have hsub_le : (I.card - 2) * SK ≤ (I.card - 2) * S1 := Nat.mul_le_mul_left _ hSK_le_S1
          omega
        omega
      have hmul_ineq : I.card * (2 * (SK + S1 + S0)) ≤ I.card * ((r + 2) * 2 ^ y) := by
        have : 2 * (I.card * (SK + S1 + S0)) ≤ 4 * (SK + (I.card - 1) * S1 + I.card * S0) := by omega
        calc I.card * (2 * (SK + S1 + S0)) = 2 * (I.card * (SK + S1 + S0)) := by
              rw [← Nat.mul_assoc, Nat.mul_comm I.card 2, Nat.mul_assoc]
          _ ≤ 4 * (SK + (I.card - 1) * S1 + I.card * S0) := this
          _ ≤ I.card * ((r + 2) * 2 ^ y) := hsum_T14
      exact Nat.le_of_mul_le_mul_left hmul_ineq (by omega)
    have hH_le : H.card ≤ (sl ∅).card + (sl {xr}).card + SK + S1 + S0 := by
      rw [slice_card_sum_eq T M hdisj hcov H]
      have heq_sl : ∑ S ∈ T.powerset, (M.powerset.filter fun B => S ∪ B ∈ H).card =
          ∑ S ∈ T.powerset, (sl S).card := Finset.sum_congr rfl fun S _ => hsl_card S
      rw [heq_sl]
      let pSet : Finset (Finset (Fin n)) :=
        ({∅, {xr}} : Finset (Finset (Fin n))) ∪
        Finset.univ.image (fun i : Fin r => ({⟨i.val, by omega⟩} : Finset (Fin n))) ∪
        I.image (fun i : Fin r => ({⟨i.val, by omega⟩, xr} : Finset (Fin n)))
      have hsub_sum : ∑ S ∈ T.powerset, (sl S).card ≤ ∑ S ∈ pSet, (sl S).card := by
        have h1 : ∑ S ∈ T.powerset, (sl S).card = ∑ S ∈ T.powerset ∩ pSet, (sl S).card := by
          symm
          refine Finset.sum_subset Finset.inter_subset_left fun S hST hnot => ?_
          have hnotp : S ∉ pSet := fun hp => hnot (Finset.mem_inter.mpr ⟨hST, hp⟩)
          by_cases hS2 : S.card ≥ 2
          · by_cases hex : ∃ i : Fin r, S = {⟨i.val, by omega⟩, xr}
            · rcases hex with ⟨i, hSeq⟩
              rw [hSeq] at hnotp ⊢
              have hni : i ∉ I := fun hi => hnotp (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩))
              have hke : Ki i = ∅ := Finset.not_nonempty_iff_eq_empty.mp fun hne =>
                hni (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
              dsimp [Ki] at hke; rw [hke, Finset.card_empty]
            · push Not at hex; rw [honly S hST hS2 hex, Finset.card_empty]
          · by_cases h0 : S.card = 0
            · exfalso; exact hnotp (Finset.mem_union_left _ (Finset.mem_union_left _
                (by simp [Finset.card_eq_zero.mp h0])))
            · rcases Finset.card_eq_one.mp (show S.card = 1 by omega) with ⟨x, rfl⟩
              have hxlt : x.val < r + 1 := (Finset.mem_filter.mp
                (Finset.mem_powerset.mp hST (Finset.mem_singleton_self x))).2
              by_cases hxr' : x.val = r
              · exfalso; exact hnotp (Finset.mem_union_left _ (Finset.mem_union_left _
                  (by simp [show x = xr from Fin.ext hxr'])))
              · exfalso; exact hnotp (Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_image.mpr ⟨⟨x.val, by omega⟩, Finset.mem_univ _, rfl⟩)))
        rw [h1]
        exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ => Nat.zero_le _
      have hb1 := my_sum_union_le
        (({∅, {xr}} : Finset (Finset (Fin n))) ∪ Finset.univ.image (fun i : Fin r => ({⟨i.val, by omega⟩} : Finset (Fin n))))
        (I.image (fun i : Fin r => ({⟨i.val, by omega⟩, xr} : Finset (Fin n)))) (fun S => (sl S).card)
      have hb2 := my_sum_union_le ({∅, {xr}} : Finset (Finset (Fin n)))
        (Finset.univ.image (fun i : Fin r => ({⟨i.val, by omega⟩} : Finset (Fin n)))) (fun S => (sl S).card)
      have hb3 : ∑ S ∈ ({∅, {xr}} : Finset (Finset (Fin n))), (sl S).card ≤ (sl ∅).card + (sl {xr}).card := by
        have h := my_sum_insert_le (∅ : Finset (Fin n)) {{xr}} (fun S => (sl S).card); rwa [Finset.sum_singleton] at h
      have hb4 : ∑ S ∈ Finset.univ.image (fun i : Fin r => ({⟨i.val, by omega⟩} : Finset (Fin n))), (sl S).card ≤
          ∑ i : Fin r, (Hi i).card := Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _
      have hb5 : ∑ S ∈ I.image (fun i : Fin r => ({⟨i.val, by omega⟩, xr} : Finset (Fin n))), (sl S).card ≤
          ∑ i ∈ I, (Ki i).card := Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _
      dsimp [pSet] at hsub_sum
      dsimp [SK] at *
      omega
    have hsl_le : ∀ S, (sl S).card ≤ 2 ^ y := fun S => by
      have hsub : sl S ⊆ (Finset.univ : Finset (Fin y)).powerset := Finset.filter_subset _ _
      have := Finset.card_le_card hsub
      rwa [Finset.card_powerset, Finset.card_univ, Fintype.card_fin] at this
    have h2H : 2 * H.card ≤ (r + 6) * 2 ^ y := by
      have h0 := hsl_le ∅
      have h1 := hsl_le {xr}
      have htot : 4 * 2 ^ y + (r + 2) * 2 ^ y = (r + 6) * 2 ^ y := by
        rw [← Nat.add_mul]; congr 1; omega
      omega
    calc 2 ^ (r + 2) * H.card = 2 ^ (r + 1) * (2 * H.card) := by
          rw [← Nat.mul_assoc, show 2 ^ (r + 1) * 2 = 2 ^ (r + 2) by rw [← pow_succ]]
      _ ≤ 2 ^ (r + 1) * ((r + 6) * 2 ^ y) := Nat.mul_le_mul_left _ h2H
      _ = (r + 6) * (2 ^ (r + 1) * 2 ^ y) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ (r + 1)) (r + 6), Nat.mul_assoc]
      _ = (r + 6) * 2 ^ (r + 1 + y) := by rw [← pow_add]
      _ = (r + 6) * 2 ^ n := by rw [show r + 1 + y = n by omega]

private lemma case_B3_2b_cross {n r : ℕ} (hr : 3 ≤ r) (hn : r + 3 ≤ n) {H : Family n}
    (hd : IsDownSet H) (hc : covering H) (hu : unionDeficitAtLeast H r 1)
    (hp_r2r1 : ({⟨r - 2, by omega⟩, ⟨r - 1, by omega⟩} : Finset (Fin n)) ∈ H)
    (G2 : Family (n - 1))
    (T M'' : Finset (Fin (n - 1)))
    (hT_def : T = Finset.univ.filter fun u => u.val < r + 1)
    (hM_def : M'' = Finset.univ \ T)
    (hlift_one : ∀ A ∈ G2, ∀ (useA : Bool), (useA = true → (⟨n - 2, by omega⟩ : Fin (n - 1)) ∈ A) →
      ∃ g ∈ H, (if useA then (⟨n - 2, by omega⟩ : Fin n) else ⟨n - 1, by omega⟩) ∈ g ∧
        (∀ u : Fin (n - 2), (⟨u.val, by omega⟩ : Fin (n - 1)) ∈ A → (⟨u.val, by omega⟩ : Fin n) ∈ g))
    (i : ℕ) (hi : i ≤ r - 3) :
    (M''.powerset.filter fun B => ({⟨i, by omega⟩} : Finset (Fin (n - 1))) ∪ B ∈ G2).card +
    (M''.powerset.filter fun B => ({⟨r, by omega⟩} : Finset (Fin (n - 1))) ∪ B ∈ G2).card ≤
    2 ^ M''.card := by
  let a : Fin n := ⟨n - 2, by omega⟩
  let b : Fin n := ⟨n - 1, by omega⟩
  let b' : Fin (n - 1) := ⟨n - 2, by omega⟩
  let embX : Fin (n - 2) → Fin n := fun u => ⟨u.val, by omega⟩
  let embX1 : Fin (n - 2) → Fin (n - 1) := fun u => ⟨u.val, by omega⟩
  refine cross_union_pair_bound M'' _ _
    (fun S hS => (Finset.mem_filter.mp hS).1) (fun S hS => (Finset.mem_filter.mp hS).1) ?_
  intro S1 hS1 S2 hS2 heq
  have h1G2 : insert ⟨i, by omega⟩ S1 ∈ G2 := by simpa using (Finset.mem_filter.mp hS1).2
  have h2G2 : insert ⟨r, by omega⟩ S2 ∈ G2 := by simpa using (Finset.mem_filter.mp hS2).2
  have hb'_mem : b' ∈ S1 ∪ S2 := by
    rw [heq, hM_def, hT_def]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]; dsimp [b']; omega⟩
  have hpair_lift : ∃ g1 ∈ H, ∃ g2 ∈ H, a ∈ g1 ∪ g2 ∧ b ∈ g1 ∪ g2 ∧
      (⟨i, by omega⟩ : Fin n) ∈ g1 ∪ g2 ∧ (⟨r, by omega⟩ : Fin n) ∈ g1 ∪ g2 ∧
      (∀ u : Fin (n - 2), embX1 u ∈ S1 ∪ S2 → embX u ∈ g1 ∪ g2) := by
    rcases Finset.mem_union.mp hb'_mem with hb1 | hb2
    · obtain ⟨g1, hg1H, hga1, hgx1⟩ := hlift_one _ h1G2 true (fun _ => Finset.mem_insert_of_mem hb1)
      obtain ⟨g2, hg2H, hgb2, hgx2⟩ := hlift_one _ h2G2 false (fun h => by cases h)
      refine ⟨g1, hg1H, g2, hg2H, Finset.mem_union_left _ (by simpa using hga1),
        Finset.mem_union_right _ (by simpa using hgb2),
        Finset.mem_union_left _ (hgx1 ⟨i, by omega⟩ (Finset.mem_insert_self _ _)),
        Finset.mem_union_right _ (hgx2 ⟨r, by omega⟩ (Finset.mem_insert_self _ _)),
        fun u hu => (Finset.mem_union.mp hu).elim
          (fun h1 => Finset.mem_union_left _ (hgx1 u (Finset.mem_insert_of_mem h1)))
          (fun h2 => Finset.mem_union_right _ (hgx2 u (Finset.mem_insert_of_mem h2)))⟩
    · obtain ⟨g1, hg1H, hgb1, hgx1⟩ := hlift_one _ h1G2 false (fun h => by cases h)
      obtain ⟨g2, hg2H, hga2, hgx2⟩ := hlift_one _ h2G2 true (fun _ => Finset.mem_insert_of_mem hb2)
      refine ⟨g1, hg1H, g2, hg2H, Finset.mem_union_right _ (by simpa using hga2),
        Finset.mem_union_left _ (by simpa using hgb1),
        Finset.mem_union_left _ (hgx1 ⟨i, by omega⟩ (Finset.mem_insert_self _ _)),
        Finset.mem_union_right _ (hgx2 ⟨r, by omega⟩ (Finset.mem_insert_self _ _)),
        fun u hu => (Finset.mem_union.mp hu).elim
          (fun h1 => Finset.mem_union_left _ (hgx1 u (Finset.mem_insert_of_mem h1)))
          (fun h2 => Finset.mem_union_right _ (hgx2 u (Finset.mem_insert_of_mem h2)))⟩
  rcases hpair_lift with ⟨g1, hg1H, g2, hg2H, haU, hbU, hiU, hrU, hxU⟩
  let f : Fin r → Finset (Fin n) := fun k =>
    if k.val = i then g1
    else if k.val = r - 1 then g2
    else if k.val = r - 2 then {⟨r - 2, by omega⟩, ⟨r - 1, by omega⟩}
    else {⟨k.val, by omega⟩}
  have hf : ∀ k, f k ∈ H := by
    intro k; dsimp [f]; split_ifs
    · exact hg1H
    · exact hg2H
    · exact hp_r2r1
    · exact singleton_mem_of_covering hd hc _
  have hbi : Finset.univ.biUnion f = Finset.univ := by
    apply Finset.Subset.antisymm (Finset.subset_univ _)
    intro w _
    have hmem_pair : w ∈ g1 ∪ g2 → w ∈ Finset.univ.biUnion f := fun hw =>
      (Finset.mem_union.mp hw).elim
        (fun hw1 => Finset.mem_biUnion.mpr ⟨⟨i, by omega⟩, Finset.mem_univ _, by simp [f, hw1]⟩)
        (fun hw2 => Finset.mem_biUnion.mpr ⟨⟨r - 1, by omega⟩, Finset.mem_univ _, by
          simp [f, show r - 1 ≠ i by omega, hw2]⟩)
    by_cases hwa : w = a
    · subst hwa; exact hmem_pair haU
    · by_cases hwb : w = b
      · subst hwb; exact hmem_pair hbU
      · by_cases hw_lt : w.val < r - 2
        · by_cases hwi : w.val = i
          · exact hmem_pair (by rwa [show w = ⟨i, by omega⟩ from Fin.ext hwi])
          · exact Finset.mem_biUnion.mpr ⟨⟨w.val, by omega⟩, Finset.mem_univ _, by
              simp [f, hwi, show w.val ≠ r - 1 by omega, show w.val ≠ r - 2 by omega]⟩
        · by_cases hwr2 : w.val = r - 2 ∨ w.val = r - 1
          · refine Finset.mem_biUnion.mpr ⟨⟨r - 2, by omega⟩, Finset.mem_univ _, ?_⟩
            simp only [f, show r - 2 ≠ i by omega, show r - 2 ≠ r - 1 by omega, ite_false, ite_true,
                       Finset.mem_insert, Finset.mem_singleton]
            exact hwr2.elim (fun h => Or.inl (Fin.ext h)) (fun h => Or.inr (Fin.ext h))
          · by_cases hwr : w.val = r
            · exact hmem_pair (by rwa [show w = ⟨r, by omega⟩ from Fin.ext hwr])
            · have hw_lt_n2 : w.val < n - 2 := by
                have h1 : w.val ≠ n - 2 := fun h => hwa (Fin.ext h)
                have h2 : w.val ≠ n - 1 := fun h => hwb (Fin.ext h)
                have := w.isLt; omega
              have hwM : embX1 ⟨w.val, hw_lt_n2⟩ ∈ M'' := by
                rw [hM_def, hT_def]
                exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]; dsimp [embX1]; omega⟩
              exact hmem_pair (hxU ⟨w.val, hw_lt_n2⟩ (heq ▸ hwM))
  have hdef := hu f hf
  rw [hbi, Finset.card_univ, Fintype.card_fin] at hdef
  omega

private lemma case_B3_2b {n r : ℕ} (hr : 3 ≤ r) (hn : r + 3 ≤ n) {H : Family n}
    (hd : IsDownSet H) (hc : covering H) (hu : unionDeficitAtLeast H r 1)
    (hp_r2r1 : ({⟨r - 2, by omega⟩, ⟨r - 1, by omega⟩} : Finset (Fin n)) ∈ H)
    (L R : Family (n - 2)) (hLR : L ⊆ R)
    (hL_def : L = Finset.univ.powerset.filter fun S => insert ⟨n - 2, by omega⟩ (S.image fun u => ⟨u.val, by omega⟩) ∈ H)
    (hR_def : R = Finset.univ.powerset.filter fun S => insert ⟨n - 1, by omega⟩ (S.image fun u => ⟨u.val, by omega⟩) ∈ H)
    (G2 : Family (n - 1))
    (hG2_def : G2 = R.image (fun S => S.image fun u : Fin (n - 2) => ⟨u.val, by omega⟩) ∪
                    L.image (fun S => insert ⟨n - 2, by omega⟩ (S.image fun u : Fin (n - 2) => ⟨u.val, by omega⟩)))
    (hG2_d : IsDownSet G2) (hG2_sh : IsShifted G2)
    (h2a : ({⟨r - 1, by omega⟩, ⟨r, by omega⟩, ⟨n - 1, by omega⟩} : Finset (Fin n)) ∉ H)
    (hH_le : H.card ≤ 2 * G2.card) :
    2 ^ (r + 2) * H.card ≤ (r + 6) * 2 ^ n := by
  let a : Fin n := ⟨n - 2, by omega⟩
  let b : Fin n := ⟨n - 1, by omega⟩
  let b' : Fin (n - 1) := ⟨n - 2, by omega⟩
  let embX : Fin (n - 2) → Fin n := fun u => ⟨u.val, by omega⟩
  let embX1 : Fin (n - 2) → Fin (n - 1) := fun u => ⟨u.val, by omega⟩
  have hG2_eq : G2 = R.image (fun S => S.image embX1) ∪ L.image (fun S => insert b' (S.image embX1)) := hG2_def
  let T : Finset (Fin (n - 1)) := Finset.univ.filter fun u => u.val < r + 1
  let M'' : Finset (Fin (n - 1)) := Finset.univ \ T
  have hT_card : T.card = r + 1 := by
    have hinj : Set.InjOn Fin.val (T : Set (Fin (n - 1))) := fun _ _ _ _ h => Fin.ext h
    have heq : T.image Fin.val = Finset.range (r + 1) := by
      ext m; simp only [Finset.mem_image, T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      exact ⟨fun ⟨u, hu, hEq⟩ => hEq ▸ hu, fun hm => ⟨⟨m, by omega⟩, hm, rfl⟩⟩
    rw [← Finset.card_image_of_injOn hinj, heq, Finset.card_range]
  have hM_card : M''.card = n - (r + 2) := by
    have hs := Finset.card_sdiff_of_subset (Finset.subset_univ T)
    have hs' : M''.card = (n - 1) - (r + 1) := by
      simpa [M'', Finset.card_univ, Fintype.card_fin, hT_card] using hs
    omega
  have hdisj : Disjoint T M'' := disjoint_sdiff_self_right
  have hcov : T ∪ M'' = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ T)
  have hAT_le : ∀ A ∈ G2, (A ∩ T).card ≤ 1 := by
    intro A hA
    by_contra hgt
    push Not at hgt
    rcases Finset.one_lt_card.mp (by omega : 1 < (A ∩ T).card) with ⟨u, hu, v, hv, huv⟩
    have hup : ({u, v} : Finset (Fin (n - 1))) ∈ G2 := hG2_d A hA {u, v} (by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact (Finset.mem_inter.mp hu).1
      · exact (Finset.mem_inter.mp hv).1)
    have hult : u.val ≤ r := by have := (Finset.mem_filter.mp (Finset.mem_inter.mp hu).2).2; omega
    have hvlt : v.val ≤ r := by have := (Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).2; omega
    have hrr : ({⟨r - 1, by omega⟩, ⟨r, by omega⟩} : Finset (Fin (n - 1))) ∈ G2 := by
      rcases lt_or_gt_of_ne huv with hlt | hgt'
      · exact shifted_pair_of_le hG2_sh hlt
          (show (⟨r - 1, by omega⟩ : Fin (n - 1)) < ⟨r, by omega⟩ by change r - 1 < r; omega)
          (by change u.val ≤ r - 1; have : u.val < v.val := hlt; omega) (by change v.val ≤ r; omega) hup
      · rw [Finset.pair_comm] at hup
        exact shifted_pair_of_le hG2_sh hgt'
          (show (⟨r - 1, by omega⟩ : Fin (n - 1)) < ⟨r, by omega⟩ by change r - 1 < r; omega)
          (by change v.val ≤ r - 1; have : v.val < u.val := hgt'; omega) (by change u.val ≤ r; omega) hup
    rw [hG2_eq] at hrr
    rcases Finset.mem_union.mp hrr with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨S, hSR, hSeq⟩
      have hS_eq : S = {⟨r - 1, by omega⟩, ⟨r, by omega⟩} := by
        ext x; have hx := Finset.ext_iff.mp hSeq (embX1 x)
        simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hxs
          rcases hx.mp ⟨x, hxs, rfl⟩ with h | h
          · exact Or.inl (Fin.ext (show x.val = r - 1 from congrArg Fin.val h))
          · exact Or.inr (Fin.ext (show x.val = r from congrArg Fin.val h))
        · rintro (rfl | rfl)
          · rcases hx.mpr (Or.inl rfl) with ⟨w, hw, he⟩
            have hw_eq : w = ⟨r - 1, by omega⟩ := Fin.ext (show w.val = r - 1 from congrArg Fin.val he)
            rwa [← hw_eq]
          · rcases hx.mpr (Or.inr rfl) with ⟨w, hw, he⟩
            have hw_eq : w = ⟨r, by omega⟩ := Fin.ext (show w.val = r from congrArg Fin.val he)
            rwa [← hw_eq]
      rw [hR_def] at hSR
      have hH := (Finset.mem_filter.mp hSR).2
      rw [hS_eq] at hH
      have heq_p : insert b (({⟨r - 1, by omega⟩, ⟨r, by omega⟩} : Finset (Fin (n - 2))).image embX) =
          {⟨r - 1, by omega⟩, ⟨r, by omega⟩, b} := by
        ext w; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_singleton]
        constructor
        · rintro (rfl | ⟨x, rfl | rfl, rfl⟩)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        · rintro (rfl | rfl | rfl)
          · exact Or.inr ⟨⟨r - 1, by omega⟩, Or.inl rfl, rfl⟩
          · exact Or.inr ⟨⟨r, by omega⟩, Or.inr rfl, rfl⟩
          · exact Or.inl rfl
      exact h2a (by rwa [heq_p] at hH)
    · rcases Finset.mem_image.mp h2 with ⟨S, _, hSeq⟩
      have hb_in : b' ∈ ({⟨r - 1, by omega⟩, ⟨r, by omega⟩} : Finset (Fin (n - 1))) := by
        rw [← hSeq]; exact Finset.mem_insert_self _ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb_in
      rcases hb_in with he | he <;> (have := congrArg Fin.val he; dsimp [b'] at this; omega)
  let K : Finset (Fin (n - 1)) → Finset (Finset (Fin (n - 1))) := fun S =>
    M''.powerset.filter fun B => S ∪ B ∈ G2
  have hK_le : ∀ S, (K S).card ≤ 2 ^ M''.card := fun S => by
    have hsub : K S ⊆ M''.powerset := Finset.filter_subset _ _
    have := Finset.card_le_card hsub; rwa [Finset.card_powerset] at this
  have hK_mono : ∀ i j : Fin (n - 1), i ≤ j → i ∈ T → j ∈ T → K {i} ⊆ K {j} := by
    intro i j hij hiT hjT B hB
    rcases Finset.mem_filter.mp hB with ⟨hBM, hBG2⟩
    refine Finset.mem_filter.mpr ⟨hBM, ?_⟩
    by_cases heq : i = j
    · rwa [← heq]
    · have hlt : i < j := lt_of_le_of_ne hij heq
      have hj_notB : j ∉ B := fun hj =>
        Finset.disjoint_left.mp hdisj hjT (Finset.mem_powerset.mp hBM hj)
      have hs := hG2_sh i j hlt ({i} ∪ B) hBG2 (by simp) (by simp [Ne.symm heq, hj_notB])
      have heq_s : insert j (({i} ∪ B).erase i) = {j} ∪ B := by
        ext w; simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
        constructor
        · rintro (rfl | ⟨hwi, rfl | hwB⟩)
          · exact Or.inl rfl
          · exact absurd rfl hwi
          · exact Or.inr hwB
        · rintro (rfl | hwB)
          · exact Or.inl rfl
          · exact Or.inr ⟨fun h => Finset.disjoint_left.mp hdisj hiT (h ▸ Finset.mem_powerset.mp hBM hwB), Or.inr hwB⟩
      rwa [heq_s] at hs
  have hlift_one : ∀ A ∈ G2, ∀ (useA : Bool), (useA = true → b' ∈ A) →
      ∃ g ∈ H, (if useA then a else b) ∈ g ∧
        (∀ u : Fin (n - 2), embX1 u ∈ A → embX u ∈ g) := by
    intro A hA useA hcond
    rw [hG2_eq] at hA
    rcases Finset.mem_union.mp hA with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨S, hSR, rfl⟩
      have huseF : useA = false := by
        cases useA
        · rfl
        · exfalso; rcases Finset.mem_image.mp (hcond rfl) with ⟨u, _, hu⟩
          have := congrArg Fin.val hu; dsimp [embX1, b'] at this; omega
      rw [hR_def] at hSR
      refine ⟨insert b (S.image embX), (Finset.mem_filter.mp hSR).2, by simp [huseF], fun u hu => ?_⟩
      rcases Finset.mem_image.mp hu with ⟨v, hv, hEq⟩
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨v, hv,
        Fin.ext (by have := congrArg Fin.val hEq; dsimp [embX1] at this; exact this)⟩)
    · rcases Finset.mem_image.mp h2 with ⟨S, hSL, rfl⟩
      cases useA
      · have hSR := hLR hSL; rw [hR_def] at hSR
        refine ⟨insert b (S.image embX), (Finset.mem_filter.mp hSR).2, by simp, fun u hu => ?_⟩
        rcases Finset.mem_insert.mp hu with he | hiu
        · exfalso; have := congrArg Fin.val he; dsimp [embX1, b'] at this; omega
        · rcases Finset.mem_image.mp hiu with ⟨v, hv, hEq⟩
          exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨v, hv,
            Fin.ext (by have := congrArg Fin.val hEq; dsimp [embX1] at this; exact this)⟩)
      · rw [hL_def] at hSL
        refine ⟨insert a (S.image embX), (Finset.mem_filter.mp hSL).2, by simp, fun u hu => ?_⟩
        rcases Finset.mem_insert.mp hu with he | hiu
        · exfalso; have := congrArg Fin.val he; dsimp [embX1, b'] at this; omega
        · rcases Finset.mem_image.mp hiu with ⟨v, hv, hEq⟩
          exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨v, hv,
            Fin.ext (by have := congrArg Fin.val hEq; dsimp [embX1] at this; exact this)⟩)
  have hK_cross : ∀ i : ℕ, (hi : i ≤ r - 3) →
      (K {⟨i, by omega⟩}).card + (K {⟨r, by omega⟩}).card ≤ 2 ^ M''.card :=
    fun i hi => case_B3_2b_cross hr hn hd hc hu hp_r2r1 G2 T M'' rfl rfl hlift_one i hi
  have hG2_le : 2 * G2.card ≤ (r + 5) * 2 ^ M''.card := by
    rw [slice_card_sum_eq T M'' hdisj hcov G2]
    let kf : ℕ → ℕ := fun m => (K (if hm : m < r + 1 then {⟨m, by omega⟩} else ∅)).card
    have hkeep : ∑ S ∈ T.powerset, (K S).card = (K ∅).card + ∑ m ∈ Finset.range (r + 1), kf m := by
      let pSet : Finset (Finset (Fin (n - 1))) :=
        insert ∅ ((Finset.range (r + 1)).image fun m =>
          if hm : m < r + 1 then ({⟨m, by omega⟩} : Finset (Fin (n - 1))) else ∅)
      have hsub : ∑ S ∈ T.powerset, (K S).card = ∑ S ∈ pSet, (K S).card := by
        have h1 : ∑ S ∈ T.powerset, (K S).card = ∑ S ∈ T.powerset ∩ pSet, (K S).card := by
          symm; refine Finset.sum_subset Finset.inter_subset_left fun S hST hnot => ?_
          have hnotp : S ∉ pSet := fun hp => hnot (Finset.mem_inter.mpr ⟨hST, hp⟩)
          by_cases hS2 : 2 ≤ S.card
          · have he : K S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun B hB => by
              have hbd := hAT_le (S ∪ B) (Finset.mem_filter.mp hB).2
              have hsubS : S ⊆ (S ∪ B) ∩ T := fun x hx =>
                Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hx, Finset.mem_powerset.mp hST hx⟩
              have := Finset.card_le_card hsubS; omega
            rw [he, Finset.card_empty]
          · by_cases h0 : S.card = 0
            · exfalso; exact hnotp (Finset.mem_insert.mpr (Or.inl (Finset.card_eq_zero.mp h0)))
            · rcases Finset.card_eq_one.mp (show S.card = 1 by omega) with ⟨x, rfl⟩
              have hxlt : x.val < r + 1 := (Finset.mem_filter.mp
                (Finset.mem_powerset.mp hST (Finset.mem_singleton_self x))).2
              exfalso; exact hnotp (Finset.mem_insert_of_mem (Finset.mem_image.mpr
                ⟨x.val, Finset.mem_range.mpr hxlt, by simp [hxlt]⟩))
        rw [h1]
        refine Finset.sum_subset Finset.inter_subset_right fun S hp hnot => ?_
        exfalso; apply hnot; refine Finset.mem_inter.mpr ⟨?_, hp⟩
        rcases Finset.mem_insert.mp hp with rfl | himg
        · exact Finset.mem_powerset.mpr (Finset.empty_subset T)
        · rcases Finset.mem_image.mp himg with ⟨m, hm, rfl⟩
          have hmlt : m < r + 1 := Finset.mem_range.mp hm
          simp only [hmlt, dite_true]
          exact Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmlt⟩))
      rw [hsub]
      have hnot_emp : (∅ : Finset (Fin (n - 1))) ∉ ((Finset.range (r + 1)).image fun m =>
          if hm : m < r + 1 then ({⟨m, by omega⟩} : Finset (Fin (n - 1))) else ∅) := by
        intro hm; rcases Finset.mem_image.mp hm with ⟨m, hm', heq⟩
        have hmlt : m < r + 1 := Finset.mem_range.mp hm'
        simp only [hmlt, dite_true] at heq
        exact Finset.singleton_ne_empty _ heq
      rw [Finset.sum_insert hnot_emp]
      congr 1
      refine Finset.sum_image ?_
      intro m1 hm1 m2 hm2 heq
      have h1 : m1 < r + 1 := Finset.mem_range.mp hm1
      have h2 : m2 < r + 1 := Finset.mem_range.mp hm2
      simp only [h1, h2, dite_true] at heq
      exact congrArg Fin.val (Finset.singleton_injective heq)
    have hsum_eq : ∑ S ∈ T.powerset, (M''.powerset.filter fun B => S ∪ B ∈ G2).card =
        ∑ S ∈ T.powerset, (K S).card := rfl
    rw [hsum_eq, hkeep]
    have hsplit_kf : ∑ m ∈ Finset.range (r + 1), kf m =
        kf 0 + (∑ m ∈ Finset.Ico 1 (r - 2), kf m) + kf (r - 2) + kf (r - 1) + kf r := by
      have h1 : Finset.range (r + 1) = Finset.range r ∪ {r} := by
        ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton]; omega
      have h2 : ∑ m ∈ Finset.range (r + 1), kf m = ∑ m ∈ Finset.range r, kf m + kf r := by
        rw [h1, Finset.sum_union (by simp), Finset.sum_singleton]
      have h3 : ∑ m ∈ Finset.range r, kf m = ∑ m ∈ Finset.range (r - 1), kf m + kf (r - 1) := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega, Finset.sum_range_succ]
      have h4 : ∑ m ∈ Finset.range (r - 1), kf m = ∑ m ∈ Finset.range (r - 2), kf m + kf (r - 2) := by
        conv_lhs => rw [show r - 1 = (r - 2) + 1 by omega, Finset.sum_range_succ]
      have h5 : ∑ m ∈ Finset.range (r - 2), kf m = kf 0 + ∑ m ∈ Finset.Ico 1 (r - 2), kf m := by
        have he : Finset.range (r - 2) = insert 0 (Finset.Ico 1 (r - 2)) := by
          ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [he, Finset.sum_insert (by simp)]
      omega
    rw [hsplit_kf]
    have hk_pair0 : kf 0 + kf r ≤ 2 ^ M''.card := by
      dsimp [kf]; simp only [show r < r + 1 by omega, dite_true]
      exact hK_cross 0 (by omega)
    have hk_mid : 2 * ∑ m ∈ Finset.Ico 1 (r - 2), kf m ≤ (r - 3) * 2 ^ M''.card := by
      calc 2 * ∑ m ∈ Finset.Ico 1 (r - 2), kf m
          = ∑ m ∈ Finset.Ico 1 (r - 2), 2 * kf m := Finset.mul_sum _ _ _
        _ ≤ ∑ _m ∈ Finset.Ico 1 (r - 2), 2 ^ M''.card := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hmlt : m < r - 2 := (Finset.mem_Ico.mp hm).2
            have hm_le : kf m ≤ kf r := by
              dsimp [kf]; simp only [show m < r + 1 by omega, show r < r + 1 by omega, dite_true]
              exact Finset.card_le_card (hK_mono ⟨m, by omega⟩ ⟨r, by omega⟩ (by change m ≤ r; omega)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩))
            have hpair_m : kf m + kf r ≤ 2 ^ M''.card := by
              dsimp [kf]; simp only [show m < r + 1 by omega, show r < r + 1 by omega, dite_true]
              exact hK_cross m (by omega)
            omega
        _ = (Finset.Ico 1 (r - 2)).card * 2 ^ M''.card := by rw [Finset.sum_const, smul_eq_mul]
        _ = (r - 3) * 2 ^ M''.card := by rw [Nat.card_Ico]; congr 1
    have hk_emp := hK_le ∅
    have hk_r2 : kf (r - 2) ≤ 2 ^ M''.card := hK_le _
    have hk_r1 : kf (r - 1) ≤ 2 ^ M''.card := hK_le _
    have htot : 8 * 2 ^ M''.card + (r - 3) * 2 ^ M''.card = (r + 5) * 2 ^ M''.card := by
      rw [← Nat.add_mul]; congr 1; omega
    omega
  calc 2 ^ (r + 2) * H.card ≤ 2 ^ (r + 2) * (2 * G2.card) := Nat.mul_le_mul_left _ hH_le
    _ ≤ 2 ^ (r + 2) * ((r + 5) * 2 ^ M''.card) := Nat.mul_le_mul_left _ hG2_le
    _ ≤ 2 ^ (r + 2) * ((r + 6) * 2 ^ M''.card) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    _ = (r + 6) * (2 ^ (r + 2) * 2 ^ M''.card) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ (r + 2)) (r + 6), Nat.mul_assoc]
    _ = (r + 6) * 2 ^ (r + 2 + M''.card) := by rw [← pow_add]
    _ = (r + 6) * 2 ^ n := by rw [hM_card, show r + 2 + (n - (r + 2)) = n by omega]

private lemma case_B3_bound {n r : ℕ} (hr : 3 ≤ r) (hn : r + 3 ≤ n) {H : Family n}
    (hd : IsDownSet H) (hc : covering H) (hu : unionDeficitAtLeast H r 1)
    (hsh : IsShifted H)
    (hp_r2r1 : ({⟨r - 2, by omega⟩, ⟨r - 1, by omega⟩} : Finset (Fin n)) ∈ H)
    (hp_0r1 : ({⟨0, by omega⟩, ⟨r + 1, by omega⟩} : Finset (Fin n)) ∈ H)
    (ih : ∀ m k : ℕ, m < n → 1 ≤ m → 3 ≤ k → ∀ G : Family m,
      covering G → unionDeficitAtLeast G k 1 → noHole G (k + 1) →
      2 ^ (k + 2) * G.card ≤ (k + 6) * 2 ^ m) :
    2 ^ (r + 2) * H.card ≤ (r + 6) * 2 ^ n := by
  let a : Fin n := ⟨n - 2, by omega⟩
  let b : Fin n := ⟨n - 1, by omega⟩
  have hab_lt : a < b := by change n - 2 < n - 1; omega
  have hab_ne : a ≠ b := ne_of_lt hab_lt
  let b' : Fin (n - 1) := ⟨n - 2, by omega⟩
  let embX : Fin (n - 2) → Fin n := fun u => ⟨u.val, by omega⟩
  let embX1 : Fin (n - 2) → Fin (n - 1) := fun u => ⟨u.val, by omega⟩
  let E : Family (n - 2) := Finset.univ.powerset.filter fun S => S.image embX ∈ H
  let L : Family (n - 2) := Finset.univ.powerset.filter fun S => insert a (S.image embX) ∈ H
  let R : Family (n - 2) := Finset.univ.powerset.filter fun S => insert b (S.image embX) ∈ H
  let B : Family (n - 2) := Finset.univ.powerset.filter fun S => insert a (insert b (S.image embX)) ∈ H
  have hBL : B ⊆ L := fun S hS =>
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
      hd _ (Finset.mem_filter.mp hS).2 _ (by
        intro w hw; simp only [Finset.mem_insert] at hw ⊢
        rcases hw with rfl | hw
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hw))⟩
  have hLR : L ⊆ R := by
    intro S hS
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
    have ha_in : a ∈ insert a (S.image embX) := Finset.mem_insert_self _ _
    have hb_out : b ∉ insert a (S.image embX) := by
      simp only [Finset.mem_insert, Finset.mem_image, not_or]
      refine ⟨hab_ne.symm, fun ⟨u, _, heq⟩ => ?_⟩
      have := congrArg Fin.val heq; dsimp [embX, b] at this; omega
    have hs := hsh a b hab_lt _ (Finset.mem_filter.mp hS).2 ha_in hb_out
    have heq : insert b ((insert a (S.image embX)).erase a) = insert b (S.image embX) := by
      ext w; simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_image]
      constructor
      · rintro (rfl | ⟨hwa, rfl | ⟨u, hu, rfl⟩⟩)
        · exact Or.inl rfl
        · exact absurd rfl hwa
        · exact Or.inr ⟨u, hu, rfl⟩
      · rintro (rfl | ⟨u, hu, rfl⟩)
        · exact Or.inl rfl
        · refine Or.inr ⟨fun he => ?_, Or.inr ⟨u, hu, rfl⟩⟩
          have := congrArg Fin.val he; dsimp [embX, a] at this; omega
    rwa [heq] at hs
  have hRE : R ⊆ E := fun S hS =>
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
      hd _ (Finset.mem_filter.mp hS).2 _ (Finset.subset_insert b _)⟩
  have hH_split : H.card = E.card + L.card + R.card + B.card := by
    let H00 := H.filter fun A => a ∉ A ∧ b ∉ A
    let H10 := H.filter fun A => a ∈ A ∧ b ∉ A
    let H01 := H.filter fun A => a ∉ A ∧ b ∈ A
    let H11 := H.filter fun A => a ∈ A ∧ b ∈ A
    have hcard_E : H00.card = E.card := by
      refine Finset.card_bij (fun A _ => Finset.univ.filter fun u : Fin (n - 2) => embX u ∈ A) ?_ ?_ ?_
      · intro A hA
        rcases Finset.mem_filter.mp hA with ⟨hAH, haA, hbA⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
        have heq : (Finset.univ.filter fun u : Fin (n - 2) => embX u ∈ A).image embX = A := by
          ext w; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun ⟨u, hu, he⟩ => he ▸ hu, fun hw => ?_⟩
          have hlt : w.val < n - 2 := by
            have h1 : w.val ≠ n - 2 := fun h => haA (by rwa [show a = w from Fin.ext h.symm])
            have h2 : w.val ≠ n - 1 := fun h => hbA (by rwa [show b = w from Fin.ext h.symm])
            have := w.isLt; omega
          exact ⟨⟨w.val, hlt⟩, hw, rfl⟩
        rwa [heq]
      · intro A1 h1 A2 h2 heq
        ext w
        by_cases hwa : w = a
        · subst hwa; simp [(Finset.mem_filter.mp h1).2.1, (Finset.mem_filter.mp h2).2.1]
        · by_cases hwb : w = b
          · subst hwb; simp [(Finset.mem_filter.mp h1).2.2, (Finset.mem_filter.mp h2).2.2]
          · have hlt : w.val < n - 2 := by
              have h1' : w.val ≠ n - 2 := fun h => hwa (Fin.ext h)
              have h2' : w.val ≠ n - 1 := fun h => hwb (Fin.ext h)
              have := w.isLt; omega
            have := Finset.ext_iff.mp heq ⟨w.val, hlt⟩; simpa [embX] using this
      · intro S hS
        refine ⟨S.image embX, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hS).2, ?_, ?_⟩, ?_⟩
        · intro hm; rcases Finset.mem_image.mp hm with ⟨u, _, he⟩; have := congrArg Fin.val he; dsimp [embX, a] at this; omega
        · intro hm; rcases Finset.mem_image.mp hm with ⟨u, _, he⟩; have := congrArg Fin.val he; dsimp [embX, b] at this; omega
        · ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨fun ⟨v, hv, he⟩ => by have : v = u := Fin.ext (by have := congrArg Fin.val he; dsimp [embX] at this; exact this); rwa [← this],
                 fun hu => ⟨u, hu, rfl⟩⟩
    have hcard_L : H10.card = L.card := by
      refine Finset.card_bij (fun A _ => Finset.univ.filter fun u : Fin (n - 2) => embX u ∈ A) ?_ ?_ ?_
      · intro A hA
        rcases Finset.mem_filter.mp hA with ⟨hAH, haA, hbA⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
        have heq : insert a ((Finset.univ.filter fun u : Fin (n - 2) => embX u ∈ A).image embX) = A := by
          ext w; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun h => h.elim (fun he => he ▸ haA) (fun ⟨u, hu, he⟩ => he ▸ hu), fun hw => ?_⟩
          by_cases hwa : w = a
          · exact Or.inl hwa
          · have hlt : w.val < n - 2 := by
              have h1 : w.val ≠ n - 2 := fun h => hwa (Fin.ext h)
              have h2 : w.val ≠ n - 1 := fun h => hbA (by rwa [show b = w from Fin.ext h.symm])
              have := w.isLt; omega
            exact Or.inr ⟨⟨w.val, hlt⟩, hw, rfl⟩
        rwa [heq]
      · intro A1 h1 A2 h2 heq
        ext w
        by_cases hwa : w = a
        · subst hwa; simp [(Finset.mem_filter.mp h1).2.1, (Finset.mem_filter.mp h2).2.1]
        · by_cases hwb : w = b
          · subst hwb; simp [(Finset.mem_filter.mp h1).2.2, (Finset.mem_filter.mp h2).2.2]
          · have hlt : w.val < n - 2 := by
              have h1' : w.val ≠ n - 2 := fun h => hwa (Fin.ext h)
              have h2' : w.val ≠ n - 1 := fun h => hwb (Fin.ext h)
              have := w.isLt; omega
            have := Finset.ext_iff.mp heq ⟨w.val, hlt⟩; simpa [embX] using this
      · intro S hS
        refine ⟨insert a (S.image embX), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hS).2, Finset.mem_insert_self _ _, ?_⟩, ?_⟩
        · simp only [Finset.mem_insert, Finset.mem_image, not_or]
          exact ⟨hab_ne.symm, fun ⟨u, _, he⟩ => by have := congrArg Fin.val he; dsimp [embX, b] at this; omega⟩
        · ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image]
          refine ⟨fun h => h.elim (fun he => by exfalso; have := congrArg Fin.val he; dsimp [embX, a] at this; omega)
            (fun ⟨v, hv, he⟩ => by have : v = u := Fin.ext (by have := congrArg Fin.val he; dsimp [embX] at this; exact this); rwa [← this]),
            fun hu => Or.inr ⟨u, hu, rfl⟩⟩
    have hcard_R : H01.card = R.card := by
      refine Finset.card_bij (fun A _ => Finset.univ.filter fun u : Fin (n - 2) => embX u ∈ A) ?_ ?_ ?_
      · intro A hA
        rcases Finset.mem_filter.mp hA with ⟨hAH, haA, hbA⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
        have heq : insert b ((Finset.univ.filter fun u : Fin (n - 2) => embX u ∈ A).image embX) = A := by
          ext w; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun h => h.elim (fun he => he ▸ hbA) (fun ⟨u, hu, he⟩ => he ▸ hu), fun hw => ?_⟩
          by_cases hwb : w = b
          · exact Or.inl hwb
          · have hlt : w.val < n - 2 := by
              have h1 : w.val ≠ n - 2 := fun h => haA (by rwa [show a = w from Fin.ext h.symm])
              have h2 : w.val ≠ n - 1 := fun h => hwb (Fin.ext h)
              have := w.isLt; omega
            exact Or.inr ⟨⟨w.val, hlt⟩, hw, rfl⟩
        rwa [heq]
      · intro A1 h1 A2 h2 heq
        ext w
        by_cases hwa : w = a
        · subst hwa; simp [(Finset.mem_filter.mp h1).2.1, (Finset.mem_filter.mp h2).2.1]
        · by_cases hwb : w = b
          · subst hwb; simp [(Finset.mem_filter.mp h1).2.2, (Finset.mem_filter.mp h2).2.2]
          · have hlt : w.val < n - 2 := by
              have h1' : w.val ≠ n - 2 := fun h => hwa (Fin.ext h)
              have h2' : w.val ≠ n - 1 := fun h => hwb (Fin.ext h)
              have := w.isLt; omega
            have := Finset.ext_iff.mp heq ⟨w.val, hlt⟩; simpa [embX] using this
      · intro S hS
        refine ⟨insert b (S.image embX), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hS).2, ?_, Finset.mem_insert_self _ _⟩, ?_⟩
        · simp only [Finset.mem_insert, Finset.mem_image, not_or]
          exact ⟨hab_ne, fun ⟨u, _, he⟩ => by have := congrArg Fin.val he; dsimp [embX, a] at this; omega⟩
        · ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image]
          refine ⟨fun h => h.elim (fun he => by exfalso; have := congrArg Fin.val he; dsimp [embX, b] at this; omega)
            (fun ⟨v, hv, he⟩ => by have : v = u := Fin.ext (by have := congrArg Fin.val he; dsimp [embX] at this; exact this); rwa [← this]),
            fun hu => Or.inr ⟨u, hu, rfl⟩⟩
    have hcard_B : H11.card = B.card := by
      refine Finset.card_bij (fun A _ => Finset.univ.filter fun u : Fin (n - 2) => embX u ∈ A) ?_ ?_ ?_
      · intro A hA
        rcases Finset.mem_filter.mp hA with ⟨hAH, haA, hbA⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
        have heq : insert a (insert b ((Finset.univ.filter fun u : Fin (n - 2) => embX u ∈ A).image embX)) = A := by
          ext w; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun h => h.elim (fun he => he ▸ haA) (fun h2 => h2.elim (fun he => he ▸ hbA) (fun ⟨u, hu, he⟩ => he ▸ hu)), fun hw => ?_⟩
          by_cases hwa : w = a
          · exact Or.inl hwa
          · by_cases hwb : w = b
            · exact Or.inr (Or.inl hwb)
            · have hlt : w.val < n - 2 := by
                have h1 : w.val ≠ n - 2 := fun h => hwa (Fin.ext h)
                have h2 : w.val ≠ n - 1 := fun h => hwb (Fin.ext h)
                have := w.isLt; omega
              exact Or.inr (Or.inr ⟨⟨w.val, hlt⟩, hw, rfl⟩)
        rwa [heq]
      · intro A1 h1 A2 h2 heq
        ext w
        by_cases hwa : w = a
        · subst hwa; simp [(Finset.mem_filter.mp h1).2.1, (Finset.mem_filter.mp h2).2.1]
        · by_cases hwb : w = b
          · subst hwb; simp [(Finset.mem_filter.mp h1).2.2, (Finset.mem_filter.mp h2).2.2]
          · have hlt : w.val < n - 2 := by
              have h1' : w.val ≠ n - 2 := fun h => hwa (Fin.ext h)
              have h2' : w.val ≠ n - 1 := fun h => hwb (Fin.ext h)
              have := w.isLt; omega
            have := Finset.ext_iff.mp heq ⟨w.val, hlt⟩; simpa [embX] using this
      · intro S hS
        refine ⟨insert a (insert b (S.image embX)),
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hS).2, Finset.mem_insert_self _ _,
            Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩, ?_⟩
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image]
        refine ⟨fun h => h.elim
          (fun he => by exfalso; have := congrArg Fin.val he; dsimp [embX, a] at this; omega)
          (fun h2 => h2.elim
            (fun he => by exfalso; have := congrArg Fin.val he; dsimp [embX, b] at this; omega)
            (fun ⟨v, hv, he⟩ => by have : v = u := Fin.ext (by have := congrArg Fin.val he; dsimp [embX] at this; exact this); rwa [← this])),
          fun hu => Or.inr (Or.inr ⟨u, hu, rfl⟩)⟩
    have hc00 : H00.card = E.card := hcard_E
    have hc10 : H10.card = L.card := hcard_L
    have hc01 : H01.card = R.card := hcard_R
    have hc11 : H11.card = B.card := hcard_B
    have hp1 : H.card = (H.filter fun A => a ∈ A).card + (H.filter fun A => a ∉ A).card :=
      (Finset.card_filter_add_card_filter_not (s := H) (fun A => a ∈ A)).symm
    have hp2 : (H.filter fun A => a ∈ A).card = H11.card + H10.card := by
      have := (Finset.card_filter_add_card_filter_not (s := H.filter fun A => a ∈ A) (fun A => b ∈ A)).symm
      rw [Finset.filter_filter, Finset.filter_filter] at this
      exact this
    have hp3 : (H.filter fun A => a ∉ A).card = H01.card + H00.card := by
      have := (Finset.card_filter_add_card_filter_not (s := H.filter fun A => a ∉ A) (fun A => b ∈ A)).symm
      rw [Finset.filter_filter, Finset.filter_filter] at this
      exact this
    omega
  -- Helper to assemble a Family (n - 1) from two Family (n - 2): P ∪ (Q + {b'})
  have hbuild_card : ∀ P Q : Family (n - 2),
      (P.image (fun S => S.image embX1) ∪ Q.image (fun S => insert b' (S.image embX1))).card =
      P.card + Q.card := by
    intro P Q
    have hdisj : Disjoint (P.image (fun S => S.image embX1)) (Q.image (fun S => insert b' (S.image embX1))) := by
      refine Finset.disjoint_left.mpr fun A h1 h2 => ?_
      rcases Finset.mem_image.mp h1 with ⟨S1, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨S2, _, heq⟩
      have hb_in : b' ∈ S1.image embX1 := by rw [← heq]; exact Finset.mem_insert_self _ _
      rcases Finset.mem_image.mp hb_in with ⟨u, _, hu⟩
      have := congrArg Fin.val hu; dsimp [embX1, b'] at this; omega
    have hinj1 : Set.InjOn (fun S : Finset (Fin (n - 2)) => S.image embX1) P := by
      intro S1 _ S2 _ heq; ext u
      have := Finset.ext_iff.mp heq (embX1 u)
      have hmem : (∃ a ∈ S1, a.val = u.val) ↔ (∃ a ∈ S2, a.val = u.val) := by simpa [embX1] using this
      exact ⟨fun hu => by rcases hmem.mp ⟨u, hu, rfl⟩ with ⟨a, ha, h⟩; rwa [← Fin.ext h],
             fun hu => by rcases hmem.mpr ⟨u, hu, rfl⟩ with ⟨a, ha, h⟩; rwa [← Fin.ext h]⟩
    have hinj2 : Set.InjOn (fun S : Finset (Fin (n - 2)) => insert b' (S.image embX1)) Q := by
      intro S1 _ S2 _ heq; ext u
      have := Finset.ext_iff.mp heq (embX1 u)
      have hne : embX1 u ≠ b' := by intro h; have := congrArg Fin.val h; dsimp [embX1, b'] at this; omega
      have hmem : (∃ a ∈ S1, a.val = u.val) ↔ (∃ a ∈ S2, a.val = u.val) := by simpa [hne, embX1] using this
      exact ⟨fun hu => by rcases hmem.mp ⟨u, hu, rfl⟩ with ⟨a, ha, h⟩; rwa [← Fin.ext h],
             fun hu => by rcases hmem.mpr ⟨u, hu, rfl⟩ with ⟨a, ha, h⟩; rwa [← Fin.ext h]⟩
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj1, Finset.card_image_of_injOn hinj2]
  have hpow_n : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
    omega
  -- Case 1: L.card + R.card ≤ E.card + B.card
  by_cases hcmp : L.card + R.card ≤ E.card + B.card
  · let G1 : Family (n - 1) :=
      E.image (fun S => S.image embX1) ∪ B.image (fun S => insert b' (S.image embX1))
    have hG1_card : G1.card = E.card + B.card := hbuild_card E B
    have hG1_cov : covering G1 := by
      intro u
      by_cases hub : u = b'
      · subst hub
        refine ⟨{b'}, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨∅, ?_, by simp⟩), Finset.mem_singleton_self _⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
        simpa using shifted_pair_of_le hsh
          (show (⟨r - 2, by omega⟩ : Fin n) < ⟨r - 1, by omega⟩ by change r - 2 < r - 1; omega)
          hab_lt (by change r - 2 ≤ n - 2; omega) (by change r - 1 ≤ n - 1; omega) hp_r2r1
      · have hlt : u.val < n - 2 := by
          have : u.val ≠ n - 2 := fun h => hub (Fin.ext h)
          have := u.isLt; omega
        refine ⟨{u}, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨{⟨u.val, hlt⟩}, ?_, by
          simp [embX1]⟩), Finset.mem_singleton_self _⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
        simpa using singleton_mem_of_covering hd hc (embX ⟨u.val, hlt⟩)
    have hG1_u : unionDeficitAtLeast G1 r 1 := by
      intro f hf
      by_contra hlt
      push Not at hlt
      have hbi_eq : Finset.univ.biUnion f = Finset.univ :=
        Finset.eq_univ_of_card _ (by
          have hle' : (Finset.univ.biUnion f).card ≤ n - 1 := by
            calc (Finset.univ.biUnion f).card ≤ (Finset.univ : Finset (Fin (n - 1))).card := Finset.card_le_univ _
              _ = n - 1 := by rw [Finset.card_univ, Fintype.card_fin]
          rw [Fintype.card_fin]; omega)
      have hpre : ∀ k : Fin r, ∃ g : Finset (Fin n), g ∈ H ∧
          (b' ∈ f k → a ∈ g ∧ b ∈ g) ∧
          (∀ u : Fin (n - 2), embX1 u ∈ f k → embX u ∈ g) := by
        intro k
        rcases Finset.mem_union.mp (hf k) with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨S, hSE, hfk⟩
          refine ⟨S.image embX, (Finset.mem_filter.mp hSE).2, ?_, ?_⟩
          · intro hb'
            rw [← hfk] at hb'
            rcases Finset.mem_image.mp hb' with ⟨u, _, hu⟩
            have := congrArg Fin.val hu; dsimp [embX1, b'] at this; omega
          · intro u hu; rw [← hfk] at hu
            rcases Finset.mem_image.mp hu with ⟨v, hv, hEq⟩
            exact Finset.mem_image.mpr ⟨v, hv, Fin.ext (by have := congrArg Fin.val hEq; dsimp [embX1] at this; exact this)⟩
        · rcases Finset.mem_image.mp h2 with ⟨S, hSB, hfk⟩
          refine ⟨insert a (insert b (S.image embX)), (Finset.mem_filter.mp hSB).2,
            fun _ => ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩, ?_⟩
          intro u hu; rw [← hfk] at hu
          rcases Finset.mem_insert.mp hu with he | hiu
          · have := congrArg Fin.val he; dsimp [embX1, b'] at this; omega
          · rcases Finset.mem_image.mp hiu with ⟨v, hv, hEq⟩
            exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_image.mpr ⟨v, hv, Fin.ext (by have := congrArg Fin.val hEq; dsimp [embX1] at this; exact this)⟩))
      choose g hgH hgb hgx using hpre
      have hbi_g : Finset.univ.biUnion g = Finset.univ := by
        apply Finset.Subset.antisymm (Finset.subset_univ _)
        intro w _
        by_cases hwa : w = a
        · subst hwa
          have hbU : b' ∈ Finset.univ.biUnion f := hbi_eq ▸ Finset.mem_univ _
          rcases Finset.mem_biUnion.mp hbU with ⟨k, _, hk⟩
          exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, (hgb k hk).1⟩
        · by_cases hwb : w = b
          · subst hwb
            have hbU : b' ∈ Finset.univ.biUnion f := hbi_eq ▸ Finset.mem_univ _
            rcases Finset.mem_biUnion.mp hbU with ⟨k, _, hk⟩
            exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, (hgb k hk).2⟩
          · have hwlt : w.val < n - 2 := by
              have h1 : w.val ≠ n - 2 := fun h => hwa (Fin.ext h)
              have h2 : w.val ≠ n - 1 := fun h => hwb (Fin.ext h)
              have := w.isLt; omega
            have hwU : embX1 ⟨w.val, hwlt⟩ ∈ Finset.univ.biUnion f := hbi_eq ▸ Finset.mem_univ _
            rcases Finset.mem_biUnion.mp hwU with ⟨k, _, hk⟩
            exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hgx k ⟨w.val, hwlt⟩ hk⟩
      have hdef := hu g hgH
      rw [hbi_g, Finset.card_univ, Fintype.card_fin] at hdef
      omega
    have hG1_nh : noHole G1 (r + 1) := by
      intro Z hZ
      let Z0 := Z.erase b'
      have hZ0_ge : r ≤ Z0.card := by
        by_cases hbZ : b' ∈ Z
        · dsimp [Z0]; rw [Finset.card_erase_of_mem hbZ, hZ]; omega
        · dsimp [Z0]; rw [Finset.erase_eq_of_notMem hbZ, hZ]; omega
      let Low : Finset (Fin (n - 1)) := Finset.univ.filter fun u => u.val < r - 2
      have hLow_le : Low.card ≤ r - 2 := by
        have hinj : Set.InjOn Fin.val (Low : Set (Fin (n - 1))) := fun _ _ _ _ h => Fin.ext h
        have hsub : Low.image Fin.val ⊆ Finset.range (r - 2) := by
          intro m hm; rcases Finset.mem_image.mp hm with ⟨u, hu, rfl⟩
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hu).2
        calc Low.card = (Low.image Fin.val).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.range (r - 2)).card := Finset.card_le_card hsub
          _ = r - 2 := Finset.card_range _
      have hRem_ge : 2 ≤ (Z0 \ Low).card := by
        have heq : Z0 \ Low = Z0 \ (Z0 ∩ Low) := by ext u; simp
        rw [heq, Finset.card_sdiff_of_subset Finset.inter_subset_left]
        have := Finset.card_le_card (Finset.inter_subset_right (s₁ := Z0) (s₂ := Low))
        omega
      rcases Finset.one_lt_card.mp (by omega : 1 < (Z0 \ Low).card) with ⟨u, hu, v, hv, huv⟩
      have hu_ge : r - 2 ≤ u.val := by
        have := (Finset.mem_sdiff.mp hu).2
        simp only [Low, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at this; exact this
      have hv_ge : r - 2 ≤ v.val := by
        have := (Finset.mem_sdiff.mp hv).2
        simp only [Low, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at this; exact this
      have hu_lt : u.val < n - 2 := by
        have : u.val ≠ n - 2 := fun h => Finset.ne_of_mem_erase (Finset.mem_sdiff.mp hu).1 (Fin.ext h)
        have := u.isLt; omega
      have hv_lt : v.val < n - 2 := by
        have : v.val ≠ n - 2 := fun h => Finset.ne_of_mem_erase (Finset.mem_sdiff.mp hv).1 (Fin.ext h)
        have := v.isLt; omega
      have hpair_in_G1 : ({u, v} : Finset (Fin (n - 1))) ∈ G1 := by
        refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨{⟨u.val, hu_lt⟩, ⟨v.val, hv_lt⟩}, ?_, by
          ext w; simp [embX1]⟩)
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
        have heq_img : ({⟨u.val, hu_lt⟩, ⟨v.val, hv_lt⟩} : Finset (Fin (n - 2))).image embX =
            {⟨u.val, by omega⟩, ⟨v.val, by omega⟩} := by ext w; simp [embX]
        rw [heq_img]
        rcases lt_or_gt_of_ne huv with hlt | hgt
        · exact shifted_pair_of_le hsh
            (show (⟨r - 2, by omega⟩ : Fin n) < ⟨r - 1, by omega⟩ by change r - 2 < r - 1; omega)
            (show (⟨u.val, by omega⟩ : Fin n) < ⟨v.val, by omega⟩ by change u.val < v.val; exact hlt)
            (by change r - 2 ≤ u.val; exact hu_ge)
            (by change r - 1 ≤ v.val; have : u.val < v.val := hlt; omega) hp_r2r1
        · rw [Finset.pair_comm]
          exact shifted_pair_of_le hsh
            (show (⟨r - 2, by omega⟩ : Fin n) < ⟨r - 1, by omega⟩ by change r - 2 < r - 1; omega)
            (show (⟨v.val, by omega⟩ : Fin n) < ⟨u.val, by omega⟩ by change v.val < u.val; exact hgt)
            (by change r - 2 ≤ v.val; exact hv_ge)
            (by change r - 1 ≤ u.val; have : v.val < u.val := hgt; omega) hp_r2r1
      exact not_subset_braceDaykin_of_pair huv
        (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hu).1)
        (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hv).1) hpair_in_G1
    have hih := ih (n - 1) r (by omega) (by omega) hr G1 hG1_cov hG1_u hG1_nh
    calc 2 ^ (r + 2) * H.card ≤ 2 ^ (r + 2) * (2 * G1.card) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * (2 ^ (r + 2) * G1.card) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ (r + 2)) 2, Nat.mul_assoc]
      _ ≤ 2 * ((r + 6) * 2 ^ (n - 1)) := Nat.mul_le_mul_left 2 hih
      _ = (r + 6) * (2 * 2 ^ (n - 1)) := by
          rw [← Nat.mul_assoc, Nat.mul_comm 2 (r + 6), Nat.mul_assoc]
      _ = (r + 6) * 2 ^ n := by rw [← hpow_n]
  -- Case 2: E.card + B.card < L.card + R.card
  · let G2 : Family (n - 1) :=
      R.image (fun S => S.image embX1) ∪ L.image (fun S => insert b' (S.image embX1))
    have hG2_card : G2.card = R.card + L.card := hbuild_card R L
    have hG2_d : IsDownSet G2 := by
      intro A hA C hCA
      by_cases hbC : b' ∈ C
      · rcases Finset.mem_union.mp hA with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨S, _, rfl⟩
          have := hCA hbC; rcases Finset.mem_image.mp this with ⟨u, _, hu⟩
          have := congrArg Fin.val hu; dsimp [embX1, b'] at this; omega
        · rcases Finset.mem_image.mp h2 with ⟨S, hSL, rfl⟩
          let SC : Finset (Fin (n - 2)) := Finset.univ.filter fun u => embX1 u ∈ C
          have hSC_sub : SC ⊆ S := by
            intro u hu
            have hmem := hCA (Finset.mem_filter.mp hu).2
            rcases Finset.mem_insert.mp hmem with he | hi
            · have := congrArg Fin.val he; dsimp [embX1, b'] at this; omega
            · rcases Finset.mem_image.mp hi with ⟨v, hv, hEq⟩
              have : v = u := Fin.ext (by have := congrArg Fin.val hEq; dsimp [embX1] at this; exact this)
              rwa [← this]
          have hSC_L : SC ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
            hd _ (Finset.mem_filter.mp hSL).2 _ (Finset.insert_subset_insert a (Finset.image_subset_image hSC_sub))⟩
          have heq_C : insert b' (SC.image embX1) = C := by
            ext w; simp only [Finset.mem_insert, Finset.mem_image, SC, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro (rfl | ⟨u, hu, rfl⟩); exact hbC; exact hu
            · intro hw
              by_cases hwb : w = b'
              · exact Or.inl hwb
              · have hlt : w.val < n - 2 := by
                  have : w.val ≠ n - 2 := fun h => hwb (Fin.ext h)
                  have := w.isLt; omega
                exact Or.inr ⟨⟨w.val, hlt⟩, hw, rfl⟩
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨SC, hSC_L, heq_C⟩)
      · let SC : Finset (Fin (n - 2)) := Finset.univ.filter fun u => embX1 u ∈ C
        have heq_C : SC.image embX1 = C := by
          ext w; simp only [Finset.mem_image, SC, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨u, hu, rfl⟩; exact hu
          · intro hw
            have hlt : w.val < n - 2 := by
              have : w.val ≠ n - 2 := fun h => hbC (by rwa [show b' = w from Fin.ext h.symm])
              have := w.isLt; omega
            exact ⟨⟨w.val, hlt⟩, hw, rfl⟩
        have hSC_R : SC ∈ R := by
          rcases Finset.mem_union.mp hA with h1 | h2
          · rcases Finset.mem_image.mp h1 with ⟨S, hSR, rfl⟩
            have hSC_sub : SC ⊆ S := by
              intro u hu
              have hmem := hCA (Finset.mem_filter.mp hu).2
              rcases Finset.mem_image.mp hmem with ⟨v, hv, hEq⟩
              have : v = u := Fin.ext (by have := congrArg Fin.val hEq; dsimp [embX1] at this; exact this)
              rwa [← this]
            exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
              hd _ (Finset.mem_filter.mp hSR).2 _ (Finset.insert_subset_insert b (Finset.image_subset_image hSC_sub))⟩
          · rcases Finset.mem_image.mp h2 with ⟨S, hSL, rfl⟩
            have hSC_sub : SC ⊆ S := by
              intro u hu
              have hmem := hCA (Finset.mem_filter.mp hu).2
              rcases Finset.mem_insert.mp hmem with he | hi
              · have := congrArg Fin.val he; dsimp [embX1, b'] at this; omega
              · rcases Finset.mem_image.mp hi with ⟨v, hv, hEq⟩
                have : v = u := Fin.ext (by have := congrArg Fin.val hEq; dsimp [embX1] at this; exact this)
                rwa [← this]
            have hL' : SC ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
              hd _ (Finset.mem_filter.mp hSL).2 _ (Finset.insert_subset_insert a (Finset.image_subset_image hSC_sub))⟩
            exact hLR hL'
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨SC, hSC_R, heq_C⟩)
    have hG2_cov : covering G2 := by
      intro u
      by_cases hub : u = b'
      · subst hub
        refine ⟨{b'}, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨∅, ?_, by simp⟩), Finset.mem_singleton_self _⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
        simpa using singleton_mem_of_covering hd hc a
      · have hlt : u.val < n - 2 := by
          have : u.val ≠ n - 2 := fun h => hub (Fin.ext h)
          have := u.isLt; omega
        refine ⟨{u}, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨{⟨u.val, hlt⟩}, ?_, by simp [embX1]⟩),
          Finset.mem_singleton_self _⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
        have hp : ({⟨u.val, by omega⟩, b} : Finset (Fin n)) ∈ H := by
          by_cases hu_le : u.val < r + 1
          · exact shifted_pair_of_le hsh
              (show (⟨0, by omega⟩ : Fin n) < ⟨r + 1, by omega⟩ by change 0 < r + 1; omega)
              (show (⟨u.val, by omega⟩ : Fin n) < b by change u.val < n - 1; omega)
              (by change 0 ≤ u.val; omega) (by change r + 1 ≤ n - 1; omega) hp_0r1
          · have hrr1 : ({⟨r, by omega⟩, ⟨r + 1, by omega⟩} : Finset (Fin n)) ∈ H :=
              shifted_pair_of_le hsh
                (show (⟨0, by omega⟩ : Fin n) < ⟨r + 1, by omega⟩ by change 0 < r + 1; omega)
                (show (⟨r, by omega⟩ : Fin n) < ⟨r + 1, by omega⟩ by change r < r + 1; omega)
                (by change 0 ≤ r; omega) le_rfl hp_0r1
            exact shifted_pair_of_le hsh
              (show (⟨r, by omega⟩ : Fin n) < ⟨r + 1, by omega⟩ by change r < r + 1; omega)
              (show (⟨u.val, by omega⟩ : Fin n) < b by change u.val < n - 1; omega)
              (by change r ≤ u.val; omega) (by change r + 1 ≤ n - 1; omega) hrr1
        rw [Finset.pair_comm] at hp
        simpa [embX] using hp
    have hG2_sh : IsShifted G2 := by
      intro i j hij A hA hiA hjA
      by_cases hjb : j = b'
      · subst hjb
        rcases Finset.mem_union.mp hA with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨S, hSR, rfl⟩
          have hi_lt : i.val < n - 2 := by have : i.val < b'.val := hij; dsimp [b'] at this; omega
          have hi_S : (⟨i.val, hi_lt⟩ : Fin (n - 2)) ∈ S := by
            rcases Finset.mem_image.mp hiA with ⟨u, hu, heq⟩
            have : u = ⟨i.val, hi_lt⟩ := Fin.ext (by have := congrArg Fin.val heq; dsimp [embX1] at this; exact this)
            rwa [← this]
          have hs_H := hsh (embX ⟨i.val, hi_lt⟩) a
            (show embX ⟨i.val, hi_lt⟩ < a by change i.val < n - 2; exact hi_lt)
            (insert b (S.image embX)) (Finset.mem_filter.mp hSR).2
            (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨i.val, hi_lt⟩, hi_S, rfl⟩))
            (by
              simp only [Finset.mem_insert, Finset.mem_image, not_or]
              refine ⟨hab_ne, fun ⟨u, _, heq⟩ => ?_⟩
              have := congrArg Fin.val heq; dsimp [embX, a] at this; omega)
          have hL_in : S.erase ⟨i.val, hi_lt⟩ ∈ L := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
            refine hd _ hs_H _ fun w hw => ?_
            simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_image] at hw ⊢
            rcases hw with rfl | ⟨u, ⟨hui, huS⟩, rfl⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨fun he => hui (Fin.ext (by have := congrArg Fin.val he; dsimp [embX] at this; exact this)),
                Or.inr ⟨u, huS, rfl⟩⟩
          have heq_set : insert b' ((S.image embX1).erase i) = insert b' ((S.erase ⟨i.val, hi_lt⟩).image embX1) := by
            ext w; simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_image]
            constructor
            · rintro (rfl | ⟨hwi, u, huS, rfl⟩)
              · exact Or.inl rfl
              · exact Or.inr ⟨u, ⟨fun he => hwi (by rw [he]), huS⟩, rfl⟩
            · rintro (rfl | ⟨u, ⟨hui, huS⟩, rfl⟩)
              · exact Or.inl rfl
              · exact Or.inr ⟨fun he => hui (Fin.ext (by have := congrArg Fin.val he; dsimp [embX1] at this; exact this)),
                  u, huS, rfl⟩
          rw [heq_set]
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hL_in, rfl⟩)
        · rcases Finset.mem_image.mp h2 with ⟨S, _, rfl⟩
          exact absurd (Finset.mem_insert_self _ _) hjA
      · have hi_lt : i.val < n - 2 := by
          have h1 : i.val < j.val := hij
          have h2 : j.val ≠ n - 2 := fun h => hjb (Fin.ext h)
          have := j.isLt; omega
        have hj_lt : j.val < n - 2 := by
          have h2 : j.val ≠ n - 2 := fun h => hjb (Fin.ext h)
          have := j.isLt; omega
        let ii : Fin (n - 2) := ⟨i.val, hi_lt⟩
        let jj : Fin (n - 2) := ⟨j.val, hj_lt⟩
        have hij_lt : embX ii < embX jj := by change i.val < j.val; exact hij
        rcases Finset.mem_union.mp hA with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨S, hSR, rfl⟩
          have hi_S : ii ∈ S := by
            rcases Finset.mem_image.mp hiA with ⟨u, hu, heq⟩
            have : u = ii := Fin.ext (by have := congrArg Fin.val heq; dsimp [embX1, ii] at this; exact this)
            rwa [← this]
          have hj_S : jj ∉ S := fun hj => hjA (Finset.mem_image.mpr ⟨jj, hj, rfl⟩)
          have hs_H := hsh (embX ii) (embX jj) hij_lt (insert b (S.image embX)) (Finset.mem_filter.mp hSR).2
            (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨ii, hi_S, rfl⟩))
            (by
              simp only [Finset.mem_insert, Finset.mem_image, not_or]
              refine ⟨by intro h; have := congrArg Fin.val h; dsimp [embX, jj, b] at this; omega,
                fun ⟨u, hu, heq⟩ => hj_S (by
                  have : u = jj := Fin.ext (by have := congrArg Fin.val heq; dsimp [embX] at this; exact this)
                  rwa [← this])⟩)
          have hR_in : insert jj (S.erase ii) ∈ R := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
            have heq_s : insert b ((insert jj (S.erase ii)).image embX) =
                insert (embX jj) ((insert b (S.image embX)).erase (embX ii)) := by
              ext w; simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_image]
              constructor
              · rintro (rfl | ⟨u, rfl | ⟨hui, huS⟩, rfl⟩)
                · exact Or.inr ⟨by intro h; have := congrArg Fin.val h; dsimp [embX, ii, b] at this; omega, Or.inl rfl⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨fun h => hui (Fin.ext (by have := congrArg Fin.val h; dsimp [embX] at this; exact this)),
                    Or.inr ⟨u, huS, rfl⟩⟩
              · rintro (rfl | ⟨hw, rfl | ⟨u, huS, rfl⟩⟩)
                · exact Or.inr ⟨jj, Or.inl rfl, rfl⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨u, Or.inr ⟨fun h => hw (by rw [h]), huS⟩, rfl⟩
            rwa [heq_s]
          have heq_set : insert j ((S.image embX1).erase i) = (insert jj (S.erase ii)).image embX1 := by
            ext w; simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_image]
            constructor
            · rintro (rfl | ⟨hwi, u, huS, rfl⟩)
              · exact ⟨jj, Or.inl rfl, rfl⟩
              · exact ⟨u, Or.inr ⟨fun h => hwi (by rw [h]), huS⟩, rfl⟩
            · rintro ⟨u, rfl | ⟨hui, huS⟩, rfl⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨fun h => hui (Fin.ext (by have := congrArg Fin.val h; dsimp [embX1, ii] at this; exact this)),
                  u, huS, rfl⟩
          rw [heq_set]
          exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, hR_in, rfl⟩)
        · rcases Finset.mem_image.mp h2 with ⟨S, hSL, rfl⟩
          have hi_S : ii ∈ S := by
            rcases Finset.mem_insert.mp hiA with he | hiu
            · exfalso; have := congrArg Fin.val he; dsimp [b'] at this; omega
            · rcases Finset.mem_image.mp hiu with ⟨u, hu, heq⟩
              have : u = ii := Fin.ext (by have := congrArg Fin.val heq; dsimp [embX1, ii] at this; exact this)
              rwa [← this]
          have hj_S : jj ∉ S := fun hj => hjA (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨jj, hj, rfl⟩))
          have hs_H := hsh (embX ii) (embX jj) hij_lt (insert a (S.image embX)) (Finset.mem_filter.mp hSL).2
            (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨ii, hi_S, rfl⟩))
            (by
              simp only [Finset.mem_insert, Finset.mem_image, not_or]
              refine ⟨by intro h; have := congrArg Fin.val h; dsimp [embX, jj, a] at this; omega,
                fun ⟨u, hu, heq⟩ => hj_S (by
                  have : u = jj := Fin.ext (by have := congrArg Fin.val heq; dsimp [embX] at this; exact this)
                  rwa [← this])⟩)
          have hL_in : insert jj (S.erase ii) ∈ L := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
            have heq_s : insert a ((insert jj (S.erase ii)).image embX) =
                insert (embX jj) ((insert a (S.image embX)).erase (embX ii)) := by
              ext w; simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_image]
              constructor
              · rintro (rfl | ⟨u, rfl | ⟨hui, huS⟩, rfl⟩)
                · exact Or.inr ⟨by intro h; have := congrArg Fin.val h; dsimp [embX, ii, a] at this; omega, Or.inl rfl⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨fun h => hui (Fin.ext (by have := congrArg Fin.val h; dsimp [embX] at this; exact this)),
                    Or.inr ⟨u, huS, rfl⟩⟩
              · rintro (rfl | ⟨hw, rfl | ⟨u, huS, rfl⟩⟩)
                · exact Or.inr ⟨jj, Or.inl rfl, rfl⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨u, Or.inr ⟨fun h => hw (by rw [h]), huS⟩, rfl⟩
            rwa [heq_s]
          have heq_set : insert j ((insert b' (S.image embX1)).erase i) =
              insert b' ((insert jj (S.erase ii)).image embX1) := by
            ext w; simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_image]
            constructor
            · rintro (rfl | ⟨hwi, rfl | ⟨u, huS, rfl⟩⟩)
              · exact Or.inr ⟨jj, Or.inl rfl, rfl⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨u, Or.inr ⟨fun h => hwi (by rw [h]), huS⟩, rfl⟩
            · rintro (rfl | ⟨u, rfl | ⟨hui, huS⟩, rfl⟩)
              · exact Or.inr ⟨by intro h; have := congrArg Fin.val h; dsimp [b'] at this; omega, Or.inl rfl⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨fun h => hui (Fin.ext (by have := congrArg Fin.val h; dsimp [embX1, ii] at this; exact this)),
                  Or.inr ⟨u, huS, rfl⟩⟩
          rw [heq_set]
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hL_in, rfl⟩)
    have hG2_u : unionDeficitAtLeast G2 r 1 := by
      intro f hf
      by_contra hlt
      push Not at hlt
      have hbi_eq : Finset.univ.biUnion f = Finset.univ :=
        Finset.eq_univ_of_card _ (by
          have hle' : (Finset.univ.biUnion f).card ≤ n - 1 := by
            calc (Finset.univ.biUnion f).card ≤ (Finset.univ : Finset (Fin (n - 1))).card := Finset.card_le_univ _
              _ = n - 1 := by rw [Finset.card_univ, Fintype.card_fin]
          rw [Fintype.card_fin]; omega)
      have hb_ex : ∃ k0 : Fin r, b' ∈ f k0 := by
        have hbU : b' ∈ Finset.univ.biUnion f := hbi_eq ▸ Finset.mem_univ _
        rcases Finset.mem_biUnion.mp hbU with ⟨k0, _, hk0⟩
        exact ⟨k0, hk0⟩
      rcases hb_ex with ⟨k0, hk0b⟩
      have hto_L : ∀ k, b' ∈ f k → ∃ S ∈ L, f k = insert b' (S.image embX1) := by
        intro k hk
        rcases Finset.mem_union.mp (hf k) with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨S, _, hfk⟩
          rw [← hfk] at hk; rcases Finset.mem_image.mp hk with ⟨u, _, hu⟩
          exfalso; have := congrArg Fin.val hu; dsimp [embX1, b'] at this; omega
        · rcases Finset.mem_image.mp h2 with ⟨S, hSL, hfk⟩
          exact ⟨S, hSL, hfk.symm⟩
      have hto_R : ∀ k, ∃ S ∈ R, ∀ u : Fin (n - 2), embX1 u ∈ f k → u ∈ S := by
        intro k
        rcases Finset.mem_union.mp (hf k) with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨S, hSR, hfk⟩
          refine ⟨S, hSR, fun u hu => ?_⟩
          rw [← hfk] at hu; rcases Finset.mem_image.mp hu with ⟨v, hv, hEq⟩
          have : v = u := Fin.ext (by have := congrArg Fin.val hEq; dsimp [embX1] at this; exact this)
          rwa [← this]
        · rcases Finset.mem_image.mp h2 with ⟨S, hSL, hfk⟩
          refine ⟨S, hLR hSL, fun u hu => ?_⟩
          rw [← hfk] at hu; rcases Finset.mem_insert.mp hu with he | hi
          · exfalso; have := congrArg Fin.val he; dsimp [embX1, b'] at this; omega
          · rcases Finset.mem_image.mp hi with ⟨v, hv, hEq⟩
            have : v = u := Fin.ext (by have := congrArg Fin.val hEq; dsimp [embX1] at this; exact this)
            rwa [← this]
      obtain ⟨S0, hS0L, hfk0⟩ := hto_L k0 hk0b
      choose SR hSR_mem hSR_keep using hto_R
      have hex_other : ∃ k1 : Fin r, k1 ≠ k0 := by
        by_cases h0 : (⟨0, by omega⟩ : Fin r) = k0
        · exact ⟨⟨1, by omega⟩, by intro h; have := congrArg Fin.val (h.trans h0.symm); dsimp at this; omega⟩
        · exact ⟨⟨0, by omega⟩, h0⟩
      rcases hex_other with ⟨k1, hk10⟩
      let g : Fin r → Finset (Fin n) := fun k =>
        if k = k0 then insert a (S0.image embX) else insert b ((SR k).image embX)
      have hg : ∀ k, g k ∈ H := by
        intro k; dsimp [g]; split_ifs with hk
        · exact (Finset.mem_filter.mp hS0L).2
        · exact (Finset.mem_filter.mp (hSR_mem k)).2
      have hbi_g : Finset.univ.biUnion g = Finset.univ := by
        apply Finset.Subset.antisymm (Finset.subset_univ _)
        intro w _
        by_cases hwa : w = a
        · subst hwa; exact Finset.mem_biUnion.mpr ⟨k0, Finset.mem_univ _, by simp [g]⟩
        · by_cases hwb : w = b
          · subst hwb; exact Finset.mem_biUnion.mpr ⟨k1, Finset.mem_univ _, by simp [g, hk10]⟩
          · have hwlt : w.val < n - 2 := by
              have h1 : w.val ≠ n - 2 := fun h => hwa (Fin.ext h)
              have h2 : w.val ≠ n - 1 := fun h => hwb (Fin.ext h)
              have := w.isLt; omega
            have hwU : embX1 ⟨w.val, hwlt⟩ ∈ Finset.univ.biUnion f := hbi_eq ▸ Finset.mem_univ _
            rcases Finset.mem_biUnion.mp hwU with ⟨k, _, hk⟩
            refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, ?_⟩
            dsimp [g]; split_ifs with hek
            · subst hek; rw [hfk0] at hk
              rcases Finset.mem_insert.mp hk with he | hi
              · exfalso; have := congrArg Fin.val he; dsimp [embX1, b'] at this; omega
              · rcases Finset.mem_image.mp hi with ⟨v, hv, hEq⟩
                exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨v, hv,
                  Fin.ext (by have := congrArg Fin.val hEq; dsimp [embX1] at this; exact this)⟩)
            · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨w.val, hwlt⟩, hSR_keep k _ hk, rfl⟩)
      have hdef := hu g hg
      rw [hbi_g, Finset.card_univ, Fintype.card_fin] at hdef
      omega
    -- Subcase 2a vs 2b on {r-1, r, n-1} ∈ H
    by_cases h2a : ({⟨r - 1, by omega⟩, ⟨r, by omega⟩, b} : Finset (Fin n)) ∈ H
    · have hp_in_G2 : ({⟨r - 1, by omega⟩, ⟨r, by omega⟩} : Finset (Fin (n - 1))) ∈ G2 := by
        refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨{⟨r - 1, by omega⟩, ⟨r, by omega⟩}, ?_, by
          ext w; simp [embX1]⟩)
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
        have heq_p : insert b (({⟨r - 1, by omega⟩, ⟨r, by omega⟩} : Finset (Fin (n - 2))).image embX) =
            {⟨r - 1, by omega⟩, ⟨r, by omega⟩, b} := by
          ext w; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_singleton]
          constructor
          · rintro (rfl | ⟨u, rfl | rfl, rfl⟩)
            · exact Or.inr (Or.inr rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
          · rintro (rfl | rfl | rfl)
            · exact Or.inr ⟨⟨r - 1, by omega⟩, Or.inl rfl, rfl⟩
            · exact Or.inr ⟨⟨r, by omega⟩, Or.inr rfl, rfl⟩
            · exact Or.inl rfl
        rw [heq_p]; exact h2a
      have hG2_nh : noHole G2 (r + 1) := by
        have hp' : ({⟨(r + 1) - 2, by omega⟩, ⟨(r + 1) - 1, by omega⟩} : Finset (Fin (n - 1))) ∈ G2 := by
          have hEq_p : ({⟨(r + 1) - 2, by omega⟩, ⟨(r + 1) - 1, by omega⟩} : Finset (Fin (n - 1))) =
              {⟨r - 1, by omega⟩, ⟨r, by omega⟩} := by
            ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro (rfl | rfl)
              · exact Or.inl rfl
              · exact Or.inr rfl
            · rintro (rfl | rfl)
              · exact Or.inl rfl
              · exact Or.inr rfl
          rwa [hEq_p]
        exact noHole_of_shifted_pair (by omega) (by omega) hG2_sh hp'
      have hih := ih (n - 1) r (by omega) (by omega) hr G2 hG2_cov hG2_u hG2_nh
      calc 2 ^ (r + 2) * H.card ≤ 2 ^ (r + 2) * (2 * G2.card) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * (2 ^ (r + 2) * G2.card) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ (r + 2)) 2, Nat.mul_assoc]
        _ ≤ 2 * ((r + 6) * 2 ^ (n - 1)) := Nat.mul_le_mul_left 2 hih
        _ = (r + 6) * (2 * 2 ^ (n - 1)) := by
            rw [← Nat.mul_assoc, Nat.mul_comm 2 (r + 6), Nat.mul_assoc]
        _ = (r + 6) * 2 ^ n := by rw [← hpow_n]
    · exact case_B3_2b hr hn hd hc hu hp_r2r1 L R hLR rfl rfl G2 rfl hG2_d hG2_sh h2a (by rw [hG2_card]; omega)

private lemma wishpool_aux : ∀ n : ℕ, 1 ≤ n → ∀ r : ℕ, 3 ≤ r → ∀ F : Family n,
    covering F → unionDeficitAtLeast F r 1 → noHole F (r + 1) →
    2 ^ (r + 2) * F.card ≤ (r + 6) * 2 ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn r hr F hcov hdef hnh
    let H0 := downClosure F
    have hH0_le : F.card ≤ H0.card := Finset.card_le_card (subset_downClosure F)
    suffices hgoal : 2 ^ (r + 2) * H0.card ≤ (r + 6) * 2 ^ n by
      exact le_trans (Nat.mul_le_mul_left _ hH0_le) hgoal
    obtain ⟨H, hHc, hd, hc, hu, hh, hcase⟩ := exists_shifted_or_last_shift H0
      (downClosure_isDownSet F) (downClosure_covering hcov)
      (downClosure_unionDeficit hdef) (downClosure_noHole hnh)
    rw [← hHc]
    by_cases hle_r : n ≤ r
    · exact False.elim (no_cover_of_le_pos hn hle_r hd hc hu)
    · by_cases heq_1 : n = r + 1
      · exact False.elim (no_cover_of_eq_succ heq_1 (by omega) hd hc hu hh)
      · by_cases heq_2 : n = r + 2
        · have hb := base_case_r_add_two heq_2 hr hd hc hu hh
          have hpow : 2 ^ (r + 2) = 2 ^ n := by rw [heq_2]
          rw [hpow, Nat.mul_comm]
          exact Nat.mul_le_mul_right (2 ^ n) hb
        · have hn3 : r + 3 ≤ n := by omega
          rcases hcase with hsh | ⟨i, j, hij, Z, hZ, hsub⟩
          · have hpair : ({⟨r - 1, by omega⟩, ⟨r, by omega⟩} : Finset (Fin n)) ∈ H := by
              have h := pair_mem_of_shifted_noHole (k := r + 1) (by omega) (by omega) hd hsh hh
              have hEq_p : ({⟨r - 1, by omega⟩, ⟨r, by omega⟩} : Finset (Fin n)) =
                  {⟨(r + 1) - 2, by omega⟩, ⟨(r + 1) - 1, by omega⟩} := by
                ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro (rfl | rfl)
                  · exact Or.inl rfl
                  · exact Or.inr rfl
                · rintro (rfl | rfl)
                  · exact Or.inl rfl
                  · exact Or.inr rfl
              rwa [hEq_p]
            by_cases hB0 : ({⟨r - 2, by omega⟩, ⟨r, by omega⟩} : Finset (Fin n)) ∉ H
            · exact case_B0_bound hr (by omega) hd hc hu hsh hpair hB0
            · push Not at hB0
              by_cases hB1 : ({⟨0, by omega⟩, ⟨r + 1, by omega⟩} : Finset (Fin n)) ∉ H
              · exact case_B1_bound hr hn3 hd hc hu hsh hpair hB1
                  (fun m k hm hm1 hk G hGc hGu hGnh => ih m hm hm1 k hk G hGc hGu hGnh)
              · push Not at hB1
                by_cases hB2 : ({⟨r - 2, by omega⟩, ⟨r - 1, by omega⟩} : Finset (Fin n)) ∉ H
                · exact case_B2_bound hr hn3 hd hc hu hsh hpair hB0 hB2 hB1
                · push Not at hB2
                  exact case_B3_bound hr hn3 hd hc hu hsh hB2 hB1
                    (fun m k hm hm1 hk G hGc hGu hGnh => ih m hm hm1 k hk G hGc hGu hGnh)
          · exact case_A_bound hr (by omega) hd hc hu hh hij hZ hsub

theorem wishpool_solution : wishpool_target_prop :=
  fun n r hn hr F hcov hdef hnh => wishpool_aux n hn r hr F hcov hdef hnh
