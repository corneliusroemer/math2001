.. _contradiction_hyp:

Contradictory hypotheses
------------------------

.. _pos_of_mul_pos_right_proof:

Example
~~~~~~~

Sometimes, we encounter a situation with two contradictory hypotheses.  At this point, there is no
need to prove anything more.  Two contradictory hypotheses mean that the situation we had
hypothesized can't actually happen.

It is quite common to encounter this when giving a proof by cases.  You might reduce the problem to
some list of cases, prove your goal in some of those cases, and prove that the other cases are
impossible.

Here is an example of this kind of reasoning.  I have written the solution very pedantically, to
make the point clearer.

.. admonition:: Lemma

   Let :math:`x` and :math:`y` be real numbers, and suppose that :math:`0<xy` and :math:`0 \le x`.
   Show that :math:`0<y`.

We have used this fact many times before -- it is one of the facts which underlie the ``cancel``
tactic.

.. admonition:: Proof

   We consider two cases, depending on whether or not :math:`y` is positive.

   **Case 1** (:math:`y \le 0`): Since :math:`0 \le x`, we have that

   .. math::

      0 &= x \cdot 0\\
      &\geq xy,

   and so it is false that :math:`0<xy`. This contradicts the hypothesis that :math:`0< xy`, so this
   case can't happen.

   **Case 2** (:math:`0 < y`): This is what we needed to prove, so we are done.

In Lean, the tactic ``contradiction`` concludes a (part of a) proof by pointing out two
contradictory hypotheses.  In the Lean translation of this example, notice that right before it's
used, the goal state is

.. code-block:: text

   y x : ℝ
   h : 0 < x * y
   hx : 0 ≤ x
   hneg : y ≤ 0
   this : ¬0 < x * y
   ⊢ 0 < y

which contains the contradictory hypotheses ``h : 0 < x * y`` and ``this : ¬0 < x * y``.  (Remember
that ``¬`` is the logical symbol for "not".  If you don't name a hypothesis, Lean labels it
``this``.)

.. code-block:: lean

   example {y : ℝ} (x : ℝ) (h : 0 < x * y) (hx : 0 ≤ x) : 0 < y := by
     obtain hneg | hpos : y ≤ 0 ∨ 0 < y := le_or_lt y 0
     · -- the case `y ≤ 0`
       have : ¬0 < x * y
       · apply not_lt_of_ge
         calc
           0 = x * 0 := by ring
           _ ≥ x * y := by rel [hneg]
       contradiction
     · -- the case `0 < y`
       apply hpos

.. _numbers_contradiction:

Example
~~~~~~~

One very common way to get a contradiction is by proving that the hypotheses imply some "obviously
false" numeric fact, whose falseness can be checked with ``numbers``.

.. admonition:: Problem

   Let :math:`t` be an integer which is less than 3, and suppose that :math:`t - 1 = 6`.  Show that
   :math:`t=13`.

.. admonition:: Solution

   We have,

   .. math::

      7 &= t\\
      &<3.

   But clearly it's false that :math:`7 <3`, contradiction.  So any conclusion (including
   :math:`t=13`) is true.

You can write this proof up in Lean directly using the ``contradiction`` tactic, as in the previous
examples:

.. code-block:: lean

   example {t : ℤ} (h2 : t < 3) (h : t - 1 = 6) : t = 13 := by
     have H :=
     calc
       7 = t := by addarith [h]
       _ < 3 := h2
     have : ¬(7 : ℤ) < 3 := by numbers
     contradiction

But the pattern is also sufficiently common that there is a shorthand in Lean.  If ``H`` is a
hypothesis whose negation can be proved by ``numbers``, then writing ``numbers at H`` will
close the goal.

.. code-block:: lean

   example {t : ℤ} (h2 : t < 3) (h : t - 1 = 6) : t = 13 := by
     have H :=
     calc
       7 = t := by addarith [h]
       _ < 3 := h2
     numbers at H -- this is a contradiction!

.. _mod_contradictory:

Example
~~~~~~~

.. admonition:: Problem

   Show that if :math:`n^2+n+1\equiv 1\mod 3` then :math:`n\equiv 0\mod 3` or
   :math:`n\equiv 2\mod 3`.

.. admonition:: Solution

   We consider cases according to the residue of :math:`n` modulo 3.  If :math:`n\equiv 0\mod 3` or
   :math:`n\equiv 2\mod 3`, then we are done.  Otherwise, :math:`n\equiv 1\mod 3`, so

   .. math::

      0 &\equiv 0 + 3 \cdot 1 \mod 3 \\
        & = 1 ^ 2 + 1 + 1\\
        &\equiv n ^ 2 + n + 1 \mod 3\\
        &\equiv 1 \mod 3,

   contradiction.

Notice that in the above proof we did some extra work to get :math:`0\equiv 1\mod 3` for the
contradiction, rather than :math:`3\equiv 1\mod 3`, which could have been obtained more easily:

.. math::

   3 & = 1 ^ 2 + 1 + 1\\
     &\equiv \ldots

For the purposes of this book, we will treat as "obviously true/false" only congruences
:math:`i\equiv j\mod n` for which :math:`0 \le i<n` and :math:`0 \le j<n`.  We will ask that
congruences involving larger numbers be explicitly reduced modulo :math:`n`, as we did here in
reducing :math:`3=1 ^ 2 + 1 + 1` to :math:`0 + 3 \cdot 1` modulo 3 and thus to :math:`0`.

The mathematical justification for this is the uniqueness lemma ``Int.existsUnique_modEq_lt``,
discussed in :numref:`Example %s <division_algorithm>`.

.. code-block:: lean

   example (n : ℤ) (hn : n ^ 2 + n + 1 ≡ 1 [ZMOD 3]) :
       n ≡ 0 [ZMOD 3] ∨ n ≡ 2 [ZMOD 3] := by
     mod_cases h : n % 3
     · -- case 1: `n ≡ 0 [ZMOD 3]`
       left
       apply h
     · -- case 2: `n ≡ 1 [ZMOD 3]`
       have H :=
         calc 0 ≡ 0 + 3 * 1 [ZMOD 3] := by extra
         _ = 1 ^ 2 + 1 + 1 := by numbers
         _ ≡ n ^ 2 + n + 1 [ZMOD 3] := by rel [h]
         _ ≡ 1 [ZMOD 3] := hn
       numbers at H -- contradiction!
     · -- case 3: `n ≡ 2 [ZMOD 3]`
       right
       apply h

.. _prime_test:

Example
~~~~~~~

We defined prime numbers in :numref:`Example %s <prime_def>`, and proved that 2 was prime. Let's now
prove a slight reformulation of the definition, which will be convenient in showing that other
numbers are prime.

.. admonition:: Lemma

   Let :math:`p` be a natural number greater than or equal to 2.  Suppose that for all natural
   numbers :math:`m` for which :math:`1<m<p`, it is not true that :math:`m` is a factor of :math:`p`.
   Show that :math:`p` is prime.

.. admonition:: Proof

   Since we are given that :math:`2 \le p`, what's left is to prove the second part of the definition
   "prime": let :math:`m` be a factor of :math:`p` (:math:`\star`); we must show that :math:`m=1` or
   :math:`m=p`.

   Since :math:`m` is a factor of :math:`p`, we have that :math:`1 \le m`. So either :math:`m=1` or
   :math:`1<m`; we consider cases accordingly.

   **Case 1** (:math:`m=1`): This immediately gives our goal that :math:`m=1` or :math:`m=p`.

   **Case 2** (:math:`1<m`):  Since :math:`m` is a factor of :math:`p`, we have that
   :math:`m \le p`. So either :math:`m=p` or :math:`m<p`; we consider cases accordingly.

   **Case 2(i)** (:math:`m=p`):  This immediately gives our goal that :math:`m=1` or :math:`m=p`.

   **Case 2(ii)** (:math:`m<p`):  We have now established that :math:`1<m<p`, and by one of the
   facts given in the problem statement, this means that :math:`m` is not a factor of :math:`p`.
   This contradicts the earlier statement (:math:`\star`).

I've filled in about half of this proof in Lean; fill in the rest, including the final
contradiction.  If you need to look up the Lean names for the size bounds on factors, they were
proved in :numref:`Example %s <dvd_bd_1>` and :numref:`Example %s <dvd_bd_2>`.

.. code-block:: lean

   example {p : ℕ} (hp : 2 ≤ p) (H : ∀ m : ℕ, 1 < m → m < p → ¬m ∣ p) : Prime p := by
     constructor
     · apply hp -- show that `2 ≤ p`
     intro m hmp
     have hp' : 0 < p := by extra
     have h1m : 1 ≤ m := Nat.pos_of_dvd_of_pos hmp hp'
     obtain hm | hm_left : 1 = m ∨ 1 < m := eq_or_lt_of_le h1m
     · -- the case `m = 1`
       left
       addarith [hm]
     -- the case `1 < m`
     sorry

We record this for future use under the Lean name ``prime_test``.

Here's an example of how this prime-testing lemma is used.

.. admonition:: Problem

   Show that 5 is prime.

.. admonition:: Solution

   Clearly :math:`2 \le 5`.  Let :math:`m` be a natural number with :math:`1<m<5`.  We must show that
   5 is not a multiple of :math:`m`. There are three cases to check:

   **Case 1** (:math:`m=2`):  Since 5 lies between the consecutive multiples
   :math:`2\cdot 2` and :math:`2 \cdot 3` of 2, it is not a multiple of 2.

   **Case 2** (:math:`m=3`):  Since 5 lies between the consecutive multiples
   :math:`3\cdot 1` and :math:`3 \cdot 2` of 3, it is not a multiple of 3.

   **Case 3** (:math:`m=4`):  Since 5 lies between the consecutive multiples
   :math:`4\cdot 1` and :math:`4 \cdot 2` of 4, it is not a multiple of 4.

.. code-block:: lean

   example : Prime 5 := by
     apply prime_test
     · numbers
     intro m hm_left hm_right
     apply Nat.not_dvd_of_exists_lt_and_lt
     interval_cases m
     · use 2
       constructor <;> numbers
     · use 1
       constructor <;> numbers
     · use 1
       constructor <;> numbers

Here ``constructor <;> numbers`` is a shorthand for

.. code-block:: lean

   constructor
   · numbers
   · numbers

More generally, ``<;>`` connects two tactics, performing the second one on every goal created by the
first one.

Example
~~~~~~~

Here's a harder example, with many cases.

.. admonition:: Problem

   Let :math:`a`, :math:`b` and :math:`c` be positive natural numbers satisfying :math:`a^2+b^2=c^2`.
   Show that :math:`3 \le a`.

Three numbers satisfying this equation are called a *Pythagorean triple*, since by Pythagoras'
theorem this means that they form the three sides of a right-angled triangle.  The natural numbers
3, 4, 5 satisfy this equation:  :math:`3^2+4^2=5^2`.  There are other solutions, like 5, 12, 13, but
we are showing in this problem that 3, 4, 5 is the smallest solution.

.. admonition:: Solution

   Either :math:`a \le 2` or  :math:`3 \le a`.  If  :math:`3 \le a` then we are done.  We will derive
   a contradiction if  :math:`a \le 2`.

   Either :math:`b \le 1` or  :math:`2 \le b`.  We will consider these two cases separately.

   **Case 1** (:math:`b \le 1`):

   We have that

   .. math::

      c ^ 2 & = a ^ 2 + b ^ 2 \\
      &\le 2^2+1^2\\
      &<3^2.

   This implies that :math:`c<3`.  We now have upper bounds :math:`a \le 2`,
   :math:`b \le 1`, :math:`c < 3`, so :math:`a` is 1 or 2, :math:`b` is 1, and :math:`c` is 1 or 2.
   We can analyze all these cases and check they don't work:

   .. math::

      1^2+1^2&\ne 1^2,\\
      2^2+1^2&\ne 1^2,\\
      1^2+1^2&\ne 2^2,\\
      2^2+1^2&\ne 2^2.

   **Case 2** (:math:`2 \le b`):

   We have that

   .. math::

      b ^ 2 &< a ^ 2 + b ^ 2 \\
          & = c ^ 2,

   so :math:`b<c`, so :math:`b+1\le c`.  But also

   .. math::

      c ^ 2 &= a ^ 2 + b ^ 2 \\
        &\le 2 ^ 2 + b ^ 2 \\
        & = b ^ 2 + 2 \cdot 2 \\
        & \le b ^ 2 + 2 b \\
        & < b ^ 2 + 2b + 1\\
        & = (b + 1) ^ 2,

   so :math:`c<b+1`, so it is false that :math:`b+1\le c`.  These two facts contradict each other.

Write this proof up in Lean.  It will be long; my version is 27 lines.

.. code-block:: lean

   example {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
       (h_pyth : a ^ 2 + b ^ 2 = c ^ 2) : 3 ≤ a := by
     sorry

Exercises
~~~~~~~~~

1. Let :math:`x` and :math:`y` be real numbers, with :math:`x` nonnegative, and let
   :math:`n` be a positive natural number.  Prove that if :math:`y^n \le x^n` then
   :math:`y\le x`.

   We have used this fact before; it's another of the lemmas which underlie the ``cancel`` tactic.

   .. code-block:: lean

      example {x y : ℝ} (n : ℕ) (hx : 0 ≤ x) (hn : 0 < n) (h : y ^ n ≤ x ^ n) :
          y ≤ x := by
        sorry

2. Show that if :math:`n^2\equiv 4\mod 5` then :math:`n\equiv 2\mod 5` or :math:`n\equiv 3\mod 5`.

   .. code-block:: lean

      example (n : ℤ) (hn : n ^ 2 ≡ 4 [ZMOD 5]) : n ≡ 2 [ZMOD 5] ∨ n ≡ 3 [ZMOD 5] := by
        sorry

3. Show that 7 is prime.

   .. code-block:: lean

      example : Prime 7 := by
        sorry

4. Give a different proof of a problem from the exercises to :numref:`Section %s <tactic_mode>`: Let
   :math:`x`
   be a rational number whose square is 4, and which is greater than 1.  Show that :math:`x=2`.

   Instead of using the ``cancel`` tactic, give a direct proof using the ideas of this section:
   break into two cases, and
   then rule out one of them. (You may find it convenient to deduce a numeric contradiction.)

   .. code-block:: lean

      example {x : ℚ} (h1 : x ^ 2 = 4) (h2 : 1 < x) : x = 2 := by
        have h3 :=
          calc
            (x + 2) * (x - 2) = x ^ 2 + 2 * x - 2 * x - 4 := by ring
            _ = 0 := by addarith [h1]
        rw [mul_eq_zero] at h3
        sorry

5. Show that a prime number is either 2 or odd.

   .. code-block:: lean

      example (p : ℕ) (h : Prime p) : p = 2 ∨ Odd p := by
        sorry
