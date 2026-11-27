.. _set_operations:

Set operations
--------------

.. _union:

Example
~~~~~~~

.. admonition:: Definition

   The *union* of two sets :math:`U` and :math:`V` in a type :math:`X`, denoted :math:`U \cup V`,
   is :math:`\{x : X \mid x \in U \lor x \in V\}`.

.. admonition:: Problem

   Let :math:`t` be a real number.  Show that
   :math:`t\in\{x:\mathbb{R}\mid-1<x\}\cup \{x:\mathbb{R}\mid x < 1\}`.

.. admonition:: Solution

   We must show that either :math:`-1<t` or :math:`t<1`.

   **Case 1** (:math:`t\le 0`): Then :math:`t<1`.

   **Case 2** (:math:`t> 0`): Then :math:`-1<t`.

After unfolding the definitions in this problem, the goal is to show that

.. code-block:: text

   ⊢ -1 < t ∨ t < 1

Here is the full proof in Lean.

.. code-block:: lean

   example (t : ℝ) : t ∈ {x : ℝ | -1 < x} ∪ {x : ℝ | x < 1} := by
     dsimp
     obtain h | h := le_or_lt t 0
     · right
       addarith [h]
     · left
       addarith [h]

Example
~~~~~~~

.. admonition:: Problem

   Show that :math:`\{1,2\}\cup\{2,4\}=\{1,2,4\}`.

After applying set extensionality and unfolding definitions in this problem, the goal state is

.. code-block:: text

   n : ℕ
   ⊢ (n = 1 ∨ n = 2) ∨ n = 2 ∨ n = 4 ↔ n = 1 ∨ n = 2 ∨ n = 4

It's possible to prove this directly -- here's how the start of such a proof would look.

.. code-block:: lean

   example : {1, 2} ∪ {2, 4} = {1, 2, 4} := by
     ext n
     dsimp
     constructor
     · intro h
       obtain (h | h) | (h | h) := h
       · left
         apply h
       · right
         left
         apply h
     -- and much, much more
       · sorry
       · sorry
     · sorry

But there's a better way: this is pure propositional logic, the situation the tactic ``exhaust`` (see
:numref:`Example %s <musketeer>`) was designed for.

.. code-block:: lean

   example : {2, 1} ∪ {2, 4} = {1, 2, 4} := by
     ext n
     dsimp
     exhaust

Example
~~~~~~~

.. admonition:: Definition

   The *intersection* of two sets :math:`U` and :math:`V` in a type :math:`X`, denoted
   :math:`U \cap V`,
   is :math:`\{x : X \mid x \in U \land x \in V\}`.

.. admonition:: Problem

   Show that
   :math:`\{-2,3\}\cap \{x:\mathbb{Q}\mid x^2=9\}\subseteq \{a:\mathbb{Q}\mid 0<a\}`.

.. admonition:: Solution

   We will show that for all rational numbers :math:`t`, if :math:`t` is -2 or 3 and :math:`t^2=9` then
   :math:`0<t`.

   Indeed, let :math:`t` be a rational number and suppose that :math:`t` is -2 or 3 and :math:`t^2=9`.

   **Case 1** (:math:`t=-2`): We then have that

   .. math::

      (-2)^2&=t^2\\
      &=9,

   contradiction.

   **Case 2** (:math:`t=3`): Then :math:`0<t` as desired.

.. code-block:: lean

   example : {-2, 3} ∩ {x : ℚ | x ^ 2 = 9} ⊆ {a : ℚ | 0 < a} := by
     dsimp [Set.subset_def]
     intro t h
     obtain ⟨(h1 | h1), h2⟩ := h
     · have :=
       calc (-2) ^ 2 = t ^ 2 := by rw [h1]
         _ = 9 := by rw [h2]
       numbers at this
     · addarith [h1]

Example
~~~~~~~

.. admonition:: Problem

   Show that
   :math:`\{n:\mathbb{N}\mid 4\le n\}\cap \{n:\mathbb{N}\mid n<7\}\subseteq\{4,5,6\}`.

.. code-block:: lean

   example : {n : ℕ | 4 ≤ n} ∩ {n : ℕ | n < 7} ⊆ {4, 5, 6} := by
     dsimp [Set.subset_def]
     intro n h
     obtain ⟨h1, h2⟩ := h
     interval_cases n <;> exhaust

Example
~~~~~~~

.. admonition:: Definition

   The *complement* of a set :math:`U`  in a type :math:`X`, denoted
   :math:`U^{c}`, is :math:`\{x : X \mid x \notin U\}`.

.. admonition:: Problem

   Show that
   :math:`\{n:\mathbb{Z}\mid n\text{ even}\}^{c}=\{n:\mathbb{Z}\mid n\text{ odd}\}`.

.. admonition:: Solution

   Let :math:`n` be an integer. We must show that :math:`n` is odd if and only if it is not even.
   This is precisely :numref:`Example %s <even_iff_not_odd>`.

.. code-block:: lean

   example : {n : ℤ | Even n}ᶜ = {n : ℤ | Odd n} := by
     ext n
     dsimp
     rw [odd_iff_not_even]

Example
~~~~~~~

The *empty set* in a type :math:`X` is the set which has no elements.  That's a slightly informal
description: here's the strict definition.

.. admonition:: Definition

   The *empty set* in a type :math:`X`, denoted :math:`\emptyset`, is :math:`\{x : X \mid \operatorname{False}\}`.

It is true by pure logic that no element of type :math:`X` belongs to the empty set in :math:`X`,
and that the empty set in :math:`X` is a subset of every set in :math:`X`.

.. code-block:: lean

   example (x : ℤ) : x ∉ ∅ := by
     dsimp
     exhaust

   example (U : Set ℤ) : ∅ ⊆ U := by
     dsimp [Set.subset_def]
     intro x
     exhaust

To show a set :math:`U` in :math:`X` is equal to the empty set, you must show that :math:`U` has
no elements.

.. admonition:: Problem

   Show that
   :math:`\{n:\mathbb{Z}\mid n\equiv 1\mod 5\}\cap\{n:\mathbb{Z}\mid n\equiv 2\mod 5\}=\emptyset`.

Let's consider the Lean proof first.  We can write something like this:

.. code-block:: lean

   example : {n : ℤ | n ≡ 1 [ZMOD 5]} ∩ {n : ℤ | n ≡ 2 [ZMOD 5]} = ∅ := by
     ext x
     dsimp
     constructor
     · intro hx
       obtain ⟨hx1, hx2⟩ := hx
       have :=
       calc 1 ≡ x [ZMOD 5] := by rel [hx1]
         _ ≡ 2 [ZMOD 5] := by rel [hx2]
       numbers at this
     · intro hx
       contradiction

But a certain amount of that proof (the ``constructor``, and the ``intro``/``contradiction`` in the
second branch of the proof) is just logical messing-around.  Now that we are familiar with the full
power of the ``exhaust`` tactic it is possible to streamline proofs like this.  Have a look at the
goal state after the ``dsimp``: it is

.. code-block:: text

   ⊢ x ≡ 1 [ZMOD 5] ∧ x ≡ 2 [ZMOD 5] ↔ False

and you might mentally simplify this to the logically equivalent

.. code-block:: text

   ⊢ ¬ (x ≡ 1 [ZMOD 5] ∧ x ≡ 2 [ZMOD 5])

This reformulation can be carried out in Lean using the incantation

.. code-block:: lean

   suffices ¬(x ≡ 1 [ZMOD 5] ∧ x ≡ 2 [ZMOD 5]) by exhaust

Here is a full proof in Lean using this approach.

.. code-block:: lean

   example : {n : ℤ | n ≡ 1 [ZMOD 5]} ∩ {n : ℤ | n ≡ 2 [ZMOD 5]} = ∅ := by
     ext x
     dsimp
     suffices ¬(x ≡ 1 [ZMOD 5] ∧ x ≡ 2 [ZMOD 5]) by exhaust
     intro hx
     obtain ⟨hx1, hx2⟩ := hx
     have :=
     calc 1 ≡ x [ZMOD 5] := by rel [hx1]
       _ ≡ 2 [ZMOD 5] := by rel [hx2]
     numbers at this

And here is that proof in words.  We combine the use of set extensionality, the
definition-unfolding, and the logically equivalent reformulation into a single paragraph of setup.

.. admonition:: Solution

   Let :math:`x` be an integer.  We will show that it is not true that both
   :math:`x\equiv 1\mod 5` and :math:`x\equiv 2\mod 5`.

   Indeed, suppose that :math:`x\equiv 1\mod 5` and :math:`x\equiv 2\mod 5`.  Then

   .. math::

      1&\equiv x\mod 5\\
      &\equiv 2\mod 5,

   contradiction.

Example
~~~~~~~

The *universe set* in a type :math:`X` is the set which contains everything in :math:`X`.
That's again a slightly informal description: here's the strict definition.

.. admonition:: Definition

   The *universe set* in a type :math:`X` is :math:`\{x : X \mid \operatorname{True}\}`.

It is true by pure logic that all elements of type :math:`X` belong to the universe set in
:math:`X`, and that every set in :math:`X` is a subset of the universe set in :math:`X`.

.. code-block:: lean

   example (x : ℤ) : x ∈ univ := by dsimp

   example (U : Set ℤ) : U ⊆ univ := by
     dsimp [Set.subset_def]
     intro x
     exhaust

Note that in Lean the universe set is denoted ``univ``.  On paper we often refer to the universe
set of :math:`X` as :math:`X`, too (even though this is not strictly correct).

To show a set :math:`U` in :math:`X` is equal to the universe set, you must show that :math:`U`
contains all elements of :math:`X`.  Here we adapt :numref:`Example %s <union>` to be a problem about
the universe set.

.. admonition:: Problem

   Show that :math:`\{x:\mathbb{R}\mid-1<x\}\cup \{x:\mathbb{R}\mid x < 1\}=\mathbb{R}`.

.. admonition:: Solution

   We must show that for all real numbers :math:`t`, either :math:`-1<t` or :math:`t<1`.

   **Case 1** (:math:`t\le 0`): Then :math:`t<1`.

   **Case 2** (:math:`t> 0`): Then :math:`-1<t`.

.. code-block:: lean

   example : {x : ℝ | -1 < x} ∪ {x : ℝ | x < 1} = univ := by
     ext t
     dsimp
     suffices -1 < t ∨ t < 1 by exhaust
     obtain h | h := le_or_lt t 0
     · right
       addarith [h]
     · left
       addarith [h]

Exercises
~~~~~~~~~

For the first four problems, I provide a tactic ``check_equality_of_explicit_sets`` which will prove
the statement if you have formulated it correctly.  This tactic simply runs ``ext``, then ``dsimp``,
then ``exhaust``:

.. code-block:: lean

   macro "check_equality_of_explicit_sets" : tactic => `(tactic| (ext; dsimp; exhaust))

1. Write in an explicitly-listed finite set without repeats, or :math:`\emptyset`, which is equal
   to :math:`\{-1,2,4,4\}\cup\{3,-2,2\}`.  When you have the correct answer, the given Lean proof
   will work.

   .. code-block:: lean

      example : {-1, 2, 4, 4} ∪ {3, -2, 2} = sorry := by check_equality_of_explicit_sets

2. Write in an explicitly-listed finite set without repeats, or :math:`\emptyset`, which is equal
   to :math:`\{0,1,2,3,4\}\cap\{0,2,4,6,8\}`.  When you have the correct answer, the given Lean proof
   will work.

   .. code-block:: lean

      example : {0, 1, 2, 3, 4} ∩ {0, 2, 4, 6, 8} = sorry := by
        check_equality_of_explicit_sets

3. Write in an explicitly-listed finite set without repeats, or :math:`\emptyset`, which is equal
   to :math:`\{1,2\}\cap\{3\}`.  When you have the correct answer, the given Lean proof
   will work.

   .. code-block:: lean

      example : {1, 2} ∩ {3} = sorry := by check_equality_of_explicit_sets

4. Write in an explicitly-listed finite set without repeats, or :math:`\emptyset`, which is equal
   to :math:`\{3,4,5\}^c\cap\{1,3,5,7,9\}`.  When you have the correct answer, the given Lean proof
   will work.

   .. code-block:: lean

      example : {3, 4, 5}ᶜ ∩ {1, 3, 5, 7, 9} = sorry := by
        check_equality_of_explicit_sets

5. Prove that
   :math:`\{r:\mathbb{Z}\mid r\equiv 7\mod 10\}\subseteq \{s:\mathbb{Z}\mid s\equiv 1\mod 2\}\cap\{t:\mathbb{Z}\mid t\equiv 2\mod 5\}`.

   .. code-block:: lean

      example : {r : ℤ | r ≡ 7 [ZMOD 10] }
          ⊆ {s : ℤ | s ≡ 1 [ZMOD 2]} ∩ {t : ℤ | t ≡ 2 [ZMOD 5]} := by
        sorry

6. Prove that
   :math:`\{n:\mathbb{Z}\mid 5\mid n\}\cap \{n:\mathbb{Z}\mid 8\mid n\}\subseteq\{n:\mathbb{Z}\mid 40\mid n\}`.

   .. code-block:: lean

      example : {n : ℤ | 5 ∣ n} ∩ {n : ℤ | 8 ∣ n} ⊆ {n : ℤ | 40 ∣ n} := by
        sorry

7. Prove that :math:`\{n:\mathbb{Z}\mid 3\mid n\}\cup \{n:\mathbb{Z}\mid 2\mid n\}\subseteq\{n:\mathbb{Z}\mid n^2\equiv 1\mod 6\}^{c}`.

   .. code-block:: lean

      example :
          {n : ℤ | 3 ∣ n} ∪ {n : ℤ | 2 ∣ n} ⊆ {n : ℤ | n ^ 2 ≡ 1 [ZMOD 6]}ᶜ := by
        sorry

8. Let us define that a set :math:`s` in a type :math:`X` has *size at least two*, if there exist
   :math:`x_1` and :math:`x_2` in :math:`s` which are different, and has *size at least
   three*, if there exist :math:`x_1`, :math:`x_2` and :math:`x_3` in :math:`s` which are all
   different.

   Let :math:`s` and :math:`t` be sets of size at least two in some type :math:`X`, and suppose
   that :math:`s \cap t` does not have size at least two.  Show that :math:`s\cup t` has size at
   least three.

   This problem features a ton of different cases.  Use ``exhaust`` liberally to knock off sub-cases.

   .. code-block:: lean

      def SizeAtLeastTwo (s : Set X) : Prop := ∃ x1 x2 : X, x1 ≠ x2 ∧ x1 ∈ s ∧ x2 ∈ s
      def SizeAtLeastThree (s : Set X) : Prop :=
        ∃ x1 x2 x3 : X, x1 ≠ x2 ∧ x1 ≠ x3 ∧ x2 ≠ x3 ∧ x1 ∈ s ∧ x2 ∈ s ∧ x3 ∈ s

      example {s t : Set X} (hs : SizeAtLeastTwo s) (ht : SizeAtLeastTwo t)
          (hst : ¬ SizeAtLeastTwo (s ∩ t)) :
          SizeAtLeastThree (s ∪ t) := by
        sorry
