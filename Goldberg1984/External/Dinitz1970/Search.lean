module

public import Goldberg1984.External.Dinitz1970.Phases
public import Goldberg1984.Machine.Loops

/-! # The breadth-first search of a residual network

`search start w` searches a residual network from the node in the register `start`, through the arcs
where the expression `w`, which reads the arc in the register `d.e`, is positive. It computes the
levels `d.lv` of the nodes, and lists the nodes that it reaches in the queue `d.q`, with their
number in `d.c`. The time is proportional to the numbers of nodes and of arcs. -/

@[expose] public section

namespace External.Dinitz1970

open Goldberg1984

variable {R : Residual} {lv q : ℕ → ℕ} {c j : ℕ} {D : Finset ℕ}

/-! ### The program -/

/-- The scan of the arc `d.a - 1`, which leaves the node `d.x`: if it has a positive residual
capacity and leads to a node without a level, this node gets the next level and joins the queue. -/
def visit (w : RealExpr) : Program :=
  "d.e" ≔ .pred "d.a" ;;
  .cond (.zero <ᵣ w)
    ("d.y" ≔ "d.v"⟪"d.e"⟫ ;;
      .cond ("d.lv"⟪"d.y"⟫ =ₙ "d.n")
        ("d.lv"⟦"d.y"⟧ ≔ .succ "d.lv"⟪"d.x"⟫ ;; "d.q"⟦"d.c"⟧ ≔ "d.y" ;; "d.c" ≔ .succ "d.c")
        .skip)
    .skip ;;
  "d.a" ≔ "d.next"⟪"d.e"⟫

/-- The scan of the node at the place `d.j` of the queue. -/
def scanNode (w : RealExpr) : Program :=
  "d.x" ≔ "d.q"⟪"d.j"⟫ ;; "d.a" ≔ "d.first"⟪"d.x"⟫ ;; .loop (𝟎 <ₙ "d.a") (visit w) ;;
    "d.j" ≔ .succ "d.j"

/-- The breadth-first search from the node `start`. -/
def search (start : String) (w : RealExpr) : Program :=
  .forLt "d.i" "d.n" ("d.lv"⟦"d.i"⟧ ≔ "d.n") ;;
  "d.lv"⟦start⟧ ≔ 𝟎 ;; "d.q"⟦𝟎⟧ ≔ start ;; "d.c" ≔ 𝟏 ;; "d.j" ≔ 𝟎 ;;
  .loop ("d.j" <ₙ "d.c") (scanNode w)

/-! ### The state of the search -/

/-- The state of the search: the levels `lv` found so far, with `k` for the nodes not reached, the
queue `q` of `c` nodes, the place `j` of the node that is scanned, and the set `D` of the arcs that
are scanned. -/
structure Searching (R : Residual) (lv q : ℕ → ℕ) (c j : ℕ) (D : Finset ℕ) : Prop where
  lt : ∀ i < c, q i < R.k
  injOn : ∀ i < c, ∀ i' < c, q i = q i' → i = i'
  mem_iff : ∀ x < R.k, lv x ≠ R.k ↔ ∃ i < c, q i = x
  level_le : ∀ i < c, lv (q i) ≤ i
  source : 0 < c ∧ q 0 = R.source
  eq_source : ∀ x < R.k, lv x = 0 → x = R.source
  sorted : ∀ i i', i ≤ i' → i' < c → lv (q i) ≤ lv (q i')
  near : ∀ i < c, j < c → lv (q i) ≤ lv (q j) + 1
  scanned : ∀ a ∈ D, lv (R.tail a) ≠ R.k ∧
    (0 < R.r a → lv (R.head a) ≠ R.k ∧ lv (R.head a) ≤ lv (R.tail a) + 1)
  pred : ∀ x < R.k, 0 < lv x → lv x ≠ R.k →
    ∃ a < R.A, 0 < R.r a ∧ R.head a = x ∧ lv (R.tail a) ≠ R.k ∧ lv x = lv (R.tail a) + 1

/-- A queue of different nodes has at most `k` entries. -/
theorem count_le_of_injOn {k : ℕ} (lt : ∀ i < c, q i < k)
    (injOn : ∀ i < c, ∀ i' < c, q i = q i' → i = i') : c ≤ k := by
  have := Finset.card_le_card_of_injOn (s := Finset.range c) (t := Finset.range k) q
    (fun i hi => by simpa using lt i (by simpa using hi))
    fun i hi i' hi' h => injOn i (by simpa using hi) i' (by simpa using hi') h
  simpa using this

namespace Searching

/-- The queue has at most `k` nodes. -/
theorem count_le (h : Searching R lv q c j D) : c ≤ R.k := count_le_of_injOn h.lt h.injOn

/-- The nodes of the queue have levels less than `k`. -/
theorem lt_of_ne (h : Searching R lv q c j D) {x : ℕ} (hx : x < R.k) (hne : lv x ≠ R.k) :
    lv x < R.k := by
  obtain ⟨i, hi, rfl⟩ := (h.mem_iff x hx).1 hne
  exact ((h.level_le i hi).trans_lt hi).trans_le h.count_le

/-- The levels are at most `k`. -/
theorem le (h : Searching R lv q c j D) {x : ℕ} (hx : x < R.k) : lv x ≤ R.k := by
  by_cases hne : lv x = R.k
  exacts [hne.le, (h.lt_of_ne hx hne).le]

/-- At the start, the queue has the source only. -/
theorem start (hR : R.Valid) (hs : lv R.source = 0) (hlv : ∀ x < R.k, x ≠ R.source → lv x = R.k)
    (hq : q 0 = R.source) : Searching R lv q 1 0 ∅ := by
  have hk := (Nat.zero_le _).trans_lt hR.source_lt
  have h0 : ∀ i < 1, q i = R.source := by
    intro i hi
    obtain rfl : i = 0 := by omega
    exact hq
  have hx0 : ∀ x < R.k, lv x ≠ R.k → x = R.source := fun x hx h =>
    not_not.1 fun hne => h (hlv x hx hne)
  refine ⟨fun i hi => ?_, fun i hi i' hi' _ => by omega, fun x hx => ⟨fun h => ?_, ?_⟩,
    fun i hi => ?_, ⟨Nat.one_pos, hq⟩, fun x hx h => hx0 x hx (by omega), ?_, ?_, by simp,
    fun x hx h h' => ?_⟩
  · rw [h0 i hi]
    exact hR.source_lt
  · exact ⟨0, Nat.one_pos, hq.trans (hx0 x hx h).symm⟩
  · rintro ⟨i, hi, rfl⟩
    rw [h0 i hi, hs]
    exact hk.ne
  · rw [h0 i hi, hs]
    exact Nat.zero_le _
  · intro i i' hii hi'
    rw [h0 i (by omega), h0 i' hi']
  · intro i hi _
    rw [h0 i hi, hq]
    exact Nat.le_succ _
  · rw [hx0 x hx h', hs] at h
    exact absurd h (lt_irrefl _)

/-- The scan of an arc without residual capacity, or that leads to a node with a level. -/
theorem skip (h : Searching R lv q c j D) (hR : R.Valid) {e : ℕ} (he : e < R.A) (hj : j < c)
    (hx : q j = R.tail e) (hy : 0 < R.r e → lv (R.head e) ≠ R.k) :
    Searching R lv q c j (insert e D) := by
  refine { h with scanned := fun a ha => ?_ }
  rcases Finset.mem_insert.1 ha with rfl | ha
  · refine ⟨(h.mem_iff _ (hR.tail_lt a he)).2 ⟨j, hj, hx⟩, fun hr => ⟨hy hr, ?_⟩⟩
    obtain ⟨i, hi, hi'⟩ := (h.mem_iff _ (hR.head_lt a he)).1 (hy hr)
    rw [← hi', ← hx]
    exact h.near i hi hj
  · exact h.scanned a ha

/-- The scan of an arc of positive residual capacity that leads to a node without a level. -/
theorem visit (h : Searching R lv q c j D) (hR : R.Valid) {e : ℕ} (he : e < R.A) (hj : j < c)
    (hx : q j = R.tail e) (hr : 0 < R.r e) (hy : lv (R.head e) = R.k) :
    Searching R (Function.update lv (R.head e) (lv (R.tail e) + 1))
      (Function.update q c (R.head e)) (c + 1) j (insert e D) := by
  have hhk := hR.head_lt e he
  have hnot : ∀ i < c, q i ≠ R.head e := fun i hi h' =>
    (h.mem_iff _ hhk).2 ⟨i, hi, h'⟩ hy
  have hne := hR.tail_ne_head e he
  have hq : ∀ i < c, Function.update q c (R.head e) i = q i := fun i hi =>
    Function.update_of_ne hi.ne _ _
  have hqc : Function.update q c (R.head e) c = R.head e := Function.update_self ..
  have hl : ∀ x ≠ R.head e, Function.update lv (R.head e) (lv (R.tail e) + 1) x = lv x :=
    fun x hx => Function.update_of_ne hx _ _
  have hlh : Function.update lv (R.head e) (lv (R.tail e) + 1) (R.head e) = lv (R.tail e) + 1 :=
    Function.update_self ..
  generalize Function.update q c (R.head e) = q' at hq hqc ⊢
  generalize Function.update lv (R.head e) (lv (R.tail e) + 1) = lv' at hl hlh ⊢
  have hcase : ∀ i < c + 1, i < c ∨ i = c := fun i hi => Nat.lt_succ_iff_lt_or_eq.1 hi
  have hlt : ∀ i < c + 1, q' i < R.k := by
    intro i hi
    rcases hcase i hi with hi | rfl
    · rw [hq i hi]
      exact h.lt i hi
    · rwa [hqc]
  have hinj : ∀ i < c + 1, ∀ i' < c + 1, q' i = q' i' → i = i' := by
    intro i hi i' hi' hii
    rcases hcase i hi with hi | rfl <;> rcases hcase i' hi' with hi' | rfl
    · rw [hq i hi, hq i' hi'] at hii
      exact h.injOn i hi i' hi' hii
    · rw [hq i hi, hqc] at hii
      exact absurd hii (hnot i hi)
    · rw [hq i' hi', hqc] at hii
      exact absurd hii.symm (hnot i' hi')
    · rfl
  have hck : c < R.k := count_le_of_injOn hlt hinj
  have hlj : lv (R.tail e) ≤ j := hx ▸ h.level_le j hj
  have hkeep : ∀ x < R.k, lv x ≠ R.k → lv' x = lv x := fun x _ hx' =>
    hl x fun h' => hx' (h' ▸ hy)
  have hold : ∀ i < c, lv' (q' i) = lv (q i) := fun i hi => by
    rw [hq i hi, hl _ (hnot i hi)]
  have hnew : lv' (q' c) = lv (q j) + 1 := by rw [hqc, hlh, hx]
  refine ⟨hlt, hinj, fun x hxk => ?_, fun i hi => ?_, ⟨Nat.succ_pos _, ?_⟩, fun x hxk hx0 => ?_,
    fun i i' hii hi' => ?_, fun i hi _ => ?_, fun a ha => ?_, fun x hxk hx0 hxk' => ?_⟩
  · by_cases hxh : x = R.head e
    · subst hxh
      refine ⟨fun _ => ⟨c, Nat.lt_succ_self _, hqc⟩, fun _ => ?_⟩
      rw [hlh]
      omega
    · rw [hl x hxh, h.mem_iff x hxk]
      constructor
      · rintro ⟨i, hi, hi'⟩
        exact ⟨i, by omega, (hq i hi).trans hi'⟩
      · rintro ⟨i, hi, hi'⟩
        rcases hcase i hi with hi | rfl
        · exact ⟨i, hi, (hq i hi).symm.trans hi'⟩
        · exact absurd (hi'.symm.trans hqc) hxh
  · rcases hcase i hi with hi | rfl
    · rw [hold i hi]
      exact h.level_le i hi
    · rw [hnew, hx]
      omega
  · rw [hq 0 h.source.1]
    exact h.source.2
  · by_cases hxh : x = R.head e
    · rw [hxh, hlh] at hx0
      exact absurd hx0 (Nat.succ_ne_zero _)
    · exact h.eq_source x hxk (hl x hxh ▸ hx0)
  · rcases hcase i' hi' with hi' | rfl
    · rw [hold i' hi', hold i (hii.trans_lt hi')]
      exact h.sorted i i' hii hi'
    · rcases hii.lt_or_eq with hii | rfl
      · rw [hold i hii, hnew]
        exact h.near i hii hj
      · exact le_rfl
  · rw [hold j hj]
    rcases hcase i hi with hi | rfl
    · rw [hold i hi]
      exact h.near i hi hj
    · exact hnew.le
  · have htail : lv (R.tail e) ≠ R.k := (h.mem_iff _ (hR.tail_lt e he)).2 ⟨j, hj, hx⟩
    rcases Finset.mem_insert.1 ha with rfl | ha
    · rw [hl _ hne, hlh]
      exact ⟨htail, fun _ => ⟨by omega, le_rfl⟩⟩
    · obtain ⟨h₁, h₂⟩ := h.scanned a ha
      have h₃ : ∀ x, lv x ≠ R.k → lv' x = lv x := fun x hx' => hl x fun h' => hx' (h' ▸ hy)
      rw [h₃ _ h₁]
      exact ⟨h₁, fun hr' => by rw [h₃ _ (h₂ hr').1]; exact h₂ hr'⟩
  · by_cases hxh : x = R.head e
    · refine ⟨e, he, hr, hxh.symm, ?_, ?_⟩
      · rw [hl _ hne]
        exact (h.mem_iff _ (hR.tail_lt e he)).2 ⟨j, hj, hx⟩
      · rw [hxh, hlh, hl _ hne]
    · rw [hl x hxh] at hx0 hxk' ⊢
      obtain ⟨a, ha, h₁, h₂, h₃, h₄⟩ := h.pred x hxk hx0 hxk'
      have : R.tail a ≠ R.head e := fun h' => h₃ (h' ▸ hy)
      exact ⟨a, ha, h₁, h₂, by rwa [hl _ this], by rwa [hl _ this]⟩

/-- The next node of the queue is scanned after the arcs of the node `j`. -/
theorem next (h : Searching R lv q c j D) : Searching R lv q c (j + 1) D :=
  { h with near := fun i hi hj =>
      (h.near i hi (by omega)).trans (Nat.succ_le_succ (h.sorted j (j + 1) (Nat.le_succ _) hj)) }

/-- At the end, when the arcs that leave the nodes of the queue are scanned, the levels are those of
the residual network. -/
theorem isLevel (h : Searching R lv q c j D) (hR : R.Valid)
    (hD : ∀ a < R.A, (∃ i < c, q i = R.tail a) → a ∈ D) :
    R.IsLevel lv ∧ R.IsClosed lv := by
  have key : ∀ a < R.A, 0 < R.r a → lv (R.tail a) < R.k →
      lv (R.head a) ≠ R.k ∧ lv (R.head a) ≤ lv (R.tail a) + 1 := fun a ha hr ht =>
    (h.scanned a (hD a ha ((h.mem_iff _ (hR.tail_lt a ha)).1 ht.ne))).2 hr
  refine ⟨⟨?_, h.eq_source, fun x hx => h.le hx, fun a ha hr ht => (key a ha hr ht).2, ?_⟩,
    fun a ha hr ht => h.lt_of_ne (hR.head_lt a ha) (key a ha hr ht).1⟩
  · rw [← h.source.2]
    exact Nat.le_zero.1 (h.level_le 0 h.source.1)
  · intro x hx h0 hk
    obtain ⟨a, ha, h₁, h₂, -, h₄⟩ := h.pred x hx h0 hk.ne
    exact ⟨a, ha, h₁, h₂, h₄⟩

end Searching

/-! ### The execution -/

/-- One turn of a loop. A proof by induction on the list that a loop reads goes through the turns
one by one. -/
private theorem wp_loop_unfold {b : Test} {P : Program} {Q : Memory → ℕ → Prop} {s : Memory} {k : ℕ}
    (hk : 1 ≤ k) (h : b.Holds s → wp P (wp (.loop b P) Q) s (k - 1))
    (h' : ¬ b.Holds s → Q s (k - 1)) : wp (.loop b P) Q s k := by
  by_cases hb : b.Holds s
  · obtain ⟨t, q, s', hr, ht, t', q', s'', hr', ht', hQ⟩ := h hb
    refine ⟨_, _, _, .loopTrue hb hr hr', by omega, ?_⟩
    convert hQ using 1
    omega
  · exact ⟨_, _, _, .loopFalse hb, hk, h' hb⟩

/-- What the search reads: the number of nodes, the heads of the arcs, the lists of the arcs that
leave the nodes, and the residual capacities, by the expression `w`. -/
structure SearchInput (w : RealExpr) (s : Memory) (R : Residual) : Prop where
  nodes : s.nat "d.n" = R.k
  head : ∀ a < R.A, s.natArray "d.v" a = R.head a
  weight : ∀ s' : Memory, s'.realArray = s.realArray → s'.natArray "d.rev" = s.natArray "d.rev" →
    s'.nat "d.e" < R.A → w.eval s' = R.r (s'.nat "d.e")
  lists : ∀ x < R.k, ∃ l : List ℕ, l.Nodup ∧ (∀ a, a ∈ l ↔ a < R.A ∧ R.tail a = x) ∧
    IsLinkedList (s.natArray "d.next") (s.natArray "d.first" x) l

variable {w : RealExpr} {s s' : Memory}

/-- A program that writes none of the names that the search reads keeps its input. -/
theorem SearchInput.frame {P : Program} (h : SearchInput w s R) (hf : Frame P s s')
    (h₁ : "d.n" ∉ P.natWrites) (h₂ : "d.v" ∉ P.natArrayWrites) (h₃ : "d.rev" ∉ P.natArrayWrites)
    (h₄ : "d.next" ∉ P.natArrayWrites) (h₅ : "d.first" ∉ P.natArrayWrites)
    (h₆ : P.realArrayWrites = []) : SearchInput w s' R where
  nodes := (hf.nat _ h₁).trans h.nodes
  head := by
    rw [hf.natArray _ h₂]
    exact h.head
  weight s'' hr hrev := by
    refine h.weight s'' (hr.trans (funext fun a => hf.realArray a ?_))
      (hrev.trans (hf.natArray _ h₃))
    rw [h₆]
    exact List.not_mem_nil
  lists := by
    rw [hf.natArray _ h₄, hf.natArray _ h₅]
    exact h.lists

/-- The state of the search in the memory. -/
def SearchState (s : Memory) (R : Residual) (j : ℕ) (D : Finset ℕ) : Prop :=
  Searching R (s.natArray "d.lv") (s.natArray "d.q") (s.nat "d.c") j D

/-- The scan of the arc `e` in the memory, in constant time. The queue keeps its first entries. -/
theorem visit_within (hR : R.Valid) (hs : SearchInput w s R) (h : SearchState s R j D) {e : ℕ}
    (he : e < R.A) (hj : j < s.nat "d.c") (hq : s.natArray "d.q" j = R.tail e)
    (hx : s.nat "d.x" = R.tail e) (ha : s.nat "d.a" = e + 1) :
    Within (visit w) s 8 fun s' => s'.nat "d.a" = s.natArray "d.next" e ∧
      SearchState s' R j (insert e D) ∧ s.nat "d.c" ≤ s'.nat "d.c" ∧
        ∀ i < s.nat "d.c", s'.natArray "d.q" i = s.natArray "d.q" i := by
  have hw : w.eval (s.setNat "d.e" e) = R.r e := by
    simpa using hs.weight (s.setNat "d.e" e) (by simp) (by simp) (by simpa using he)
  have hh := hs.head e he
  have hn := hs.nodes
  apply Within.of_wp
  simp only [visit, wp_seq, wp_cond, wp_setNat, wp_setNatArray, wp_skip, NatExpr.eval,
    RealExpr.eval, Test.Holds, ha, Nat.add_sub_cancel, hw]
  refine ⟨by omega, by omega, fun hr => ⟨by omega, by omega, fun hy => ?_, fun hy => ?_⟩,
    fun hr => ?_⟩
  · simp only [Memory.nat_setNat, Memory.natArray_setNat, ite_true, reduceIte, String.reduceEq, hh,
      hn] at hy
    have := h.visit hR he hj hq hr hy
    refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
    · simp
    · simpa [SearchState, hh, hx] using this
    · simp
    · intro i hi
      simp [hi.ne]
  · simp only [Memory.nat_setNat, Memory.natArray_setNat, ite_true, reduceIte, String.reduceEq, hh,
      hn] at hy
    have := h.skip hR he hj hq fun _ => hy
    exact ⟨by omega, by omega, by simp, by simpa [SearchState] using this, by simp, by simp⟩
  · have := h.skip hR he hj hq fun h' => absurd h' hr
    exact ⟨by omega, by omega, by simp, by simpa [SearchState] using this, by simp, by simp⟩

theorem visit_natWrites :
    (visit w).natWrites = ["d.e", "d.y", "d.c", "d.a"] := rfl

theorem visit_natArrayWrites : (visit w).natArrayWrites = ["d.lv", "d.q"] := rfl

theorem visit_realArrayWrites : (visit w).realArrayWrites = [] := rfl

/-- The scan of the list `l` of arcs that leave the node at the place `j` of the queue. -/
theorem scanList_within (hR : R.Valid) (l : List ℕ) (s : Memory) (D : Finset ℕ)
    (hs : SearchInput w s R) (h : SearchState s R j D) {x : ℕ} (hj : j < s.nat "d.c")
    (hq : s.natArray "d.q" j = x) (hx : s.nat "d.x" = x)
    (hl : IsLinkedList (s.natArray "d.next") (s.nat "d.a") l)
    (hmem : ∀ e ∈ l, e < R.A ∧ R.tail e = x) :
    Within (.loop (𝟎 <ₙ "d.a") (visit w)) s (9 * l.length + 1) fun s' =>
      SearchState s' R j (D ∪ l.toFinset) ∧ s.nat "d.c" ≤ s'.nat "d.c" ∧
        ∀ i < s.nat "d.c", s'.natArray "d.q" i = s.natArray "d.q" i := by
  induction l generalizing s D with
  | nil =>
    have hl : s.nat "d.a" = 0 := hl
    apply Within.of_wp
    exact wp_loop_unfold (by omega) (fun h => by simp [hl] at h) fun _ => by simpa using h
  | cons e l ih =>
    obtain ⟨ha, hl⟩ := hl
    obtain ⟨he, rfl⟩ := hmem e (by simp)
    apply Within.of_wp
    refine wp_loop_unfold (by omega) (fun _ => ?_) fun h => by simp [ha] at h
    rw [List.length_cons]
    refine (visit_within hR hs h he hj hq hx ha).wp (by omega) ?_
    rintro s₁ k₁ ⟨ha₁, h₁, hc₁, hq₁⟩ hf hk₁
    have hs₁ := hs.frame hf (by simp [visit_natWrites]) (by simp [visit_natArrayWrites])
      (by simp [visit_natArrayWrites]) (by simp [visit_natArrayWrites])
      (by simp [visit_natArrayWrites]) visit_realArrayWrites
    refine (ih s₁ (insert e D) hs₁ h₁ (hj.trans_le hc₁) ((hq₁ j hj).trans hq)
      ((hf.nat "d.x" (by simp [visit_natWrites])).trans hx) ?_
      fun i hi => hmem i (List.mem_cons_of_mem _ hi)).wp (by omega) ?_
    · rwa [ha₁, hf.natArray "d.next" (by simp [visit_natArrayWrites])]
    · rintro s₂ k₂ ⟨h₂, hc₂, hq₂⟩ - -
      refine ⟨?_, hc₁.trans hc₂, fun i hi => (hq₂ i (hi.trans_le hc₁)).trans (hq₁ i hi)⟩
      rwa [List.toFinset_cons, Finset.union_insert, ← Finset.insert_union]

/-- The arcs that leave the first `j` nodes of the queue. -/
def scannedArcs (R : Residual) (q : ℕ → ℕ) (j : ℕ) : Finset ℕ :=
  {a ∈ Finset.range R.A | ∃ i < j, q i = R.tail a}

theorem mem_scannedArcs {a : ℕ} : a ∈ scannedArcs R q j ↔ a < R.A ∧ ∃ i < j, q i = R.tail a := by
  simp [scannedArcs]

theorem card_scannedArcs_le : (scannedArcs R q j).card ≤ R.A :=
  (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range _)

/-- The scan of a node, in a time proportional to the number of arcs that it adds. -/
theorem scanNode_within (hR : R.Valid) (hs : SearchInput w s R)
    (h : SearchState s R j (scannedArcs R (s.natArray "d.q") j)) (hj : s.nat "d.j" = j)
    (hjc : j < s.nat "d.c") : ∃ d, Within (scanNode w) s (9 * d + 4) fun s' =>
      SearchState s' R (j + 1) (scannedArcs R (s'.natArray "d.q") (j + 1)) ∧
        s'.nat "d.j" = j + 1 ∧ j + 1 ≤ s'.nat "d.c" ∧
        (scannedArcs R (s.natArray "d.q") j).card + d =
          (scannedArcs R (s'.natArray "d.q") (j + 1)).card := by
  obtain ⟨x, hx⟩ : ∃ x, s.natArray "d.q" j = x := ⟨_, rfl⟩
  obtain ⟨l, hnd, hmem, hl⟩ := hs.lists x (hx ▸ h.lt j hjc)
  have hnew : ∀ q' : ℕ → ℕ, (∀ i < s.nat "d.c", q' i = s.natArray "d.q" i) →
      scannedArcs R q' (j + 1) = scannedArcs R (s.natArray "d.q") j ∪ l.toFinset := by
    intro q' hq'
    ext a
    rw [Finset.mem_union, mem_scannedArcs, mem_scannedArcs, List.mem_toFinset, hmem]
    constructor
    · rintro ⟨ha, i, hi, hi'⟩
      rw [hq' i (by omega)] at hi'
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      exacts [.inl ⟨ha, i, hi, hi'⟩, .inr ⟨ha, hi'.symm.trans hx⟩]
    · rintro (⟨ha, i, hi, hi'⟩ | ⟨ha, ha'⟩)
      · exact ⟨ha, i, by omega, (hq' i (by omega)).trans hi'⟩
      · exact ⟨ha, j, by omega, (hq' j hjc).trans (hx.trans ha'.symm)⟩
  have hdisj : Disjoint (scannedArcs R (s.natArray "d.q") j) l.toFinset := by
    rw [Finset.disjoint_left]
    intro a ha ha'
    obtain ⟨-, i, hi, hi'⟩ := mem_scannedArcs.1 ha
    have := ((hmem a).1 (List.mem_toFinset.1 ha')).2
    have := h.injOn i (hi.trans hjc) j hjc (hi'.trans (this.trans hx.symm))
    omega
  refine ⟨l.length, Within.of_wp ?_⟩
  rw [scanNode, wp_seq, wp_setNat, wp_seq, wp_setNat, wp_seq]
  refine ⟨by omega, by omega, ?_⟩
  simp only [NatExpr.eval, hj, hx, Memory.nat_setNat, Memory.natArray_setNat, reduceIte]
  set s₀ := (s.setNat "d.x" x).setNat "d.a" (s.natArray "d.first" x) with hs₀
  have hs₁ : SearchInput w s₀ R :=
    ⟨by simpa [s₀] using hs.nodes, by simpa [s₀] using hs.head, by simpa [s₀] using hs.weight,
      by simpa [s₀] using hs.lists⟩
  refine (scanList_within hR l s₀ _ hs₁ (by simpa [s₀, SearchState] using h) (x := x)
    (by simpa [s₀] using hjc) (by simpa [s₀] using hx) (by simp [s₀]) (by simpa [s₀] using hl)
    fun e he => (hmem e).1 he).wp (by omega) ?_
  rintro s₁ k₁ ⟨h₁, hc₁, hq₁⟩ hf hk₁
  have hj₁ : s₁.nat "d.j" = j :=
    (hf.nat "d.j" (by simp [Program.natWrites, visit_natWrites])).trans (by simpa [s₀] using hj)
  have hc₀ : s₀.nat "d.c" = s.nat "d.c" := by simp [s₀]
  have hq₀ : s₀.natArray "d.q" = s.natArray "d.q" := by simp [s₀]
  rw [hc₀] at hc₁ hq₁
  rw [hq₀] at hq₁
  have := hnew _ hq₁
  rw [wp_setNat]
  refine ⟨by omega, ?_, by simp [hj₁], ?_, ?_⟩
  · simp only [SearchState, Memory.nat_setNat, Memory.natArray_setNat, reduceIte, String.reduceEq,
      this]
    exact h₁.next
  · simp only [Memory.nat_setNat, reduceIte, String.reduceEq]
    omega
  · rw [Memory.natArray_setNat, this, Finset.card_union_of_disjoint hdisj,
      List.toFinset_card_of_nodup hnd]

theorem scanNode_natWrites :
    (scanNode w).natWrites = ["d.x", "d.a", "d.e", "d.y", "d.c", "d.a", "d.j"] := rfl

theorem scanNode_natArrayWrites : (scanNode w).natArrayWrites = ["d.lv", "d.q"] := rfl

theorem scanNode_realArrayWrites : (scanNode w).realArrayWrites = [] := rfl

/-- The breadth-first search computes the levels of the residual network, in time `O(k + A)`. -/
theorem search_within {start : String} (hR : R.Valid) (hs : SearchInput w s R)
    (hstart : s.nat start = R.source) (hi : start ≠ "d.i") :
    Within (search start w) s (9 * R.A + 8 * R.k + 7) fun s' =>
      R.IsLevel (s'.natArray "d.lv") ∧ R.IsClosed (s'.natArray "d.lv") ∧
        HoldsLevels s' R (s'.natArray "d.lv") := by
  have hsk := hR.source_lt
  apply Within.of_wp
  rw [search, wp_seq]
  refine (Within.forLt (i := "d.i") (c := 1) (fun j t => ∀ x < j, t.natArray "d.lv" x = R.k)
    (by simp) hs.nodes (by simp) ?_).wp (by omega) ?_
  · intro j t hj hij hn ht
    refine Within.of_wp ?_
    simp only [wp_setNatArray, NatExpr.eval, hij, hn]
    refine ⟨by omega, by simp [hij], by simp [hn], fun x hx => ?_⟩
    simp only [Memory.natArray_setNat, Memory.natArray_setNatArray, reduceIte,
      Function.update_apply]
    split_ifs with h
    · rfl
    · exact ht x (by omega)
  rintro s₁ k₁ ⟨h₁, hn₁, -⟩ hf hk₁
  have hs₁ : SearchInput w s₁ R := hs.frame hf
    (by simp [Program.forLt, Program.natWrites]) (by simp [Program.forLt, Program.natArrayWrites])
    (by simp [Program.forLt, Program.natArrayWrites])
    (by simp [Program.forLt, Program.natArrayWrites])
    (by simp [Program.forLt, Program.natArrayWrites]) rfl
  have hst : s₁.nat start = R.source :=
    (hf.nat start (by simpa [Program.forLt, Program.natWrites] using hi)).trans hstart
  clear hf hs
  simp only [wp_seq, wp_setNatArray, wp_setNat, NatExpr.eval, hst, Memory.nat_setNatArray]
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  refine wp_loop (fun t k => ∃ j, t.nat "d.j" = j ∧ j ≤ t.nat "d.c" ∧ SearchInput w t R ∧
    SearchState t R j (scannedArcs R (t.natArray "d.q") j) ∧
      9 * R.A + 5 * R.k + 1 ≤ k + 9 * (scannedArcs R (t.natArray "d.q") j).card + 5 * j)
    ⟨0, by simp, by simp, ?_, ?_, by omega⟩ ?_
  · exact ⟨by simpa using hs₁.nodes, by simpa using hs₁.head, by simpa using hs₁.weight,
      by simpa using hs₁.lists⟩
  · have h0 : ∀ q : ℕ → ℕ, scannedArcs R q 0 = ∅ := fun q => by simp [scannedArcs]
    rw [h0]
    refine Searching.start hR ?_ ?_ ?_
    · simp
    · intro x hx hne
      simp [hne, h₁ x hx]
    · simp
  · rintro t k ⟨j, hj, hjc, hs, h, hk⟩
    have hcard := card_scannedArcs_le (R := R) (q := t.natArray "d.q") (j := j)
    have hck := h.count_le
    refine ⟨by omega, fun hb => ?_, fun hb => ?_⟩
    · have hb : j < t.nat "d.c" := by simpa [hj] using hb
      obtain ⟨d, hd⟩ := scanNode_within hR hs h hj hb
      have hle : (scannedArcs R (t.natArray "d.q") j).card + d ≤ R.A := by
        obtain ⟨_, _, t', _, _, _, _, _, h'⟩ := hd
        exact h'.trans_le card_scannedArcs_le
      refine hd.wp (by omega) ?_
      rintro t' k' ⟨h', hj', hjc', hd'⟩ hf hk'
      refine ⟨j + 1, hj', hjc', hs.frame hf (by simp [scanNode_natWrites])
        (by simp [scanNode_natArrayWrites]) (by simp [scanNode_natArrayWrites])
        (by simp [scanNode_natArrayWrites]) (by simp [scanNode_natArrayWrites])
        scanNode_realArrayWrites, h', by omega⟩
    · have hb : j = t.nat "d.c" := by
        have : ¬ j < t.nat "d.c" := by simpa [hj] using hb
        omega
      subst hb
      obtain ⟨h₁, h₂⟩ := h.isLevel hR fun a ha ha' => mem_scannedArcs.2 ⟨ha, ha'⟩
      refine ⟨h₁, h₂, fun _ _ => rfl, hck, fun x hx => ?_, h.lt, h.injOn, h.sorted⟩
      rw [← h.mem_iff x hx]
      exact ⟨fun h' => h'.ne, h.lt_of_ne hx⟩

end External.Dinitz1970
