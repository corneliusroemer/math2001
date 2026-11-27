.. _lemmas:

Invoking lemmas
---------------

Example
~~~~~~~

Here's a style of problem we haven't seen before, in which the goal is a *disequality*,
:math:`x\ne 1`, rather than an equality (:math:`=`) or inequality (:math:`\le`, :math:`<`,
:math:`\ge`, :math:`>`).

.. admonition:: Problem

   Let :math:`x` be a rational number, and suppose that :math:`3x=2`.  Show that :math:`x\ne 1`.

.. admonition:: Solution

   It suffices to prove that :math:`x< 1`.  Indeed,

   .. math::

      x &= (3x)/3 \\
      &=2/3 \\
      &< 1.

What happened in this problem?  We used a piece of "general knowledge", that if one number is
strictly smaller than another then they can't be the same.  Or at least, this feels like general
knowledge -- just common sense! -- but really it is a *lemma*:  a fact that has been proved already
[#]_
by us or someone else, and which we are allowed to invoke in our proof.

When working in Lean, if we want to invoke a lemma in this way, we need to call it out by name.
Someone earlier, in the big Lean mathematical library, has proved this fact and named it
``ne_of_lt``: [#]_

.. code-block:: lean

   lemma ne_of_lt {a b : ℚ} (h : a < b) : a ≠ b :=

We can invoke this lemma in our problem using the Lean ``apply`` tactic.  At the start of our work
on the problem,

.. code-block:: lean

   example {x : ℚ} (hx : 3 * x = 2) : x ≠ 1 := by

our goal state looks like this:

.. code-block:: text

   x : ℚ
   hx : 3 * x = 2
   ⊢ x ≠ 1

When we ``apply`` the lemma, with our cursor at the end of this line,

.. code-block:: lean

   example {x : ℚ} (hx : 3 * x = 2) : x ≠ 1 := by
     apply ne_of_lt

the goal state has changed to this:

.. code-block:: text

   x : ℚ
   hx : 3 * x = 2
   ⊢ x < 1

So ``apply ne_of_lt`` changes (only) the goal: it transforms the goal ``x ≠ 1`` into the goal
``x < 1``, which we can then solve by our usual methods for inequalities.

.. code-block:: lean

   example {x : ℚ} (hx : 3 * x = 2) : x ≠ 1 := by
     apply ne_of_lt
     calc
       x = 3 * x / 3 := by ring
       _ = 2 / 3 := by rw [hx]
       _ < 1 := by numbers

Comparing the text proof and the Lean proof, you will notice that the phrasing in invoking the
lemma is rather different.  In text, I said,

   It suffices to prove that :math:`x< 1`. Indeed, ....

That is, I effectively stated what the new goal would be, and left the reader to figure out what
piece of general knowledge I used to make this change to the goal.  In Lean, I don't need to state
what the new goal is, because my reader can find this out for herself by inspecting the goal state.
But I do need to explicitly mention the name of the lemma,

.. code-block:: lean

   apply ne_of_lt

because "it's general knowledge!" is not a precise enough justification for Lean to find it.

.. _ne_of_gt:

Example
~~~~~~~

Here's a similar problem, in which I will prove a disequality by showing the left-hand side is
*larger*, rather than (as in the previous problem) *smaller*.

.. admonition:: Problem

   Let :math:`y` be a real number.  Show that :math:`y ^ 2 +  1\ne 0`.

.. admonition:: Solution

   It suffices to prove that :math:`0 < y ^ 2 + 1`, which is clear since squares are nonnegative.

Exercise: Express the solution to this problem in Lean.

.. code-block:: lean

   example {y : ℝ} : y ^ 2 + 1 ≠ 0 := by
     sorry

Use the lemma ``ne_of_gt``:

.. code-block:: lean

   lemma ne_of_gt {a b : ℝ} (h : a > b) : a ≠ b :=

.. _sum_sq_eq_zero1:

Example
~~~~~~~

.. admonition:: Problem

   Let :math:`a` and :math:`b` be real numbers, and suppose that :math:`a^2+b^2=0`.  Show that
   :math:`a ^ 2 = 0`.

.. admonition:: Solution

   It suffices to prove that both :math:`a ^ 2 \le 0` and :math:`a ^ 2 \ge 0`.  The second is clear
   since squares are nonnegative.  For the first,

   .. math::

      a ^ 2 &\le a ^ 2 + b ^ 2\\
      &=0.

In Lean use this lemma, the "antisymmetry of the :math:`\le` relation":

.. _le_antisymm:

.. code-block:: lean

   lemma le_antisymm {a b : α} (h1 : a ≤ b) (h2 : b ≤ a) : a = b :=

Here is the full proof in Lean.

.. code-block:: lean

   example {a b : ℝ} (h1 : a ^ 2 + b ^ 2 = 0) : a ^ 2 = 0 := by
     apply le_antisymm
     calc
       a ^ 2 ≤ a ^ 2 + b ^ 2 := by extra
       _ = 0 := h1
     extra

Notice that after applying the lemma, the infoview shows *two* goals!

.. code-block:: text

   2 goals

   a b : ℝ
   h1 : a ^ 2 + b ^ 2 = 0
   ⊢ a ^ 2 ≤ 0

   a b : ℝ
   h1 : a ^ 2 + b ^ 2 = 0
   ⊢ 0 ≤ a ^ 2

This mathematically is not surprising, since the lemma had two preconditions, both of which we
need to justify.
Anyway, having multiple goals is perfectly possible in Lean -- there can be many goals at any one
time, and the mechanism is simply that any code you write acts on the first goal on the list (until
it's resolved, then work starts on the second goal, etc).

Exercises
~~~~~~~~~

1. Let :math:`m` be an integer for which :math:`m + 1=5`.  Show that :math:`3m\ne 6`.

   You may wish to use the fact that two numbers are not equal if the first is greater than the
   second (you'll need the lemma ``ne_of_gt``, as in :numref:`Example %s <ne_of_gt>`).

   .. code-block:: lean

      example {m : ℤ} (hm : m + 1 = 5) : 3 * m ≠ 6 := by
        sorry

2. Let :math:`s` be a rational number for which :math:`3s \le -6` and
   :math:`2s \ge -4`. Show that :math:`s=-2`.

   You will probably use the lemma ``le_antisymm``, stating if :math:`x\le y` and
   :math:`x\ge y` then :math:`x = y`.

   .. code-block:: lean

      example {s : ℚ} (h1 : 3 * s ≤ -6) (h2 : 2 * s ≥ -4) : s = -2 := by
        sorry

.. rubric:: Footnotes

.. [#] In this case, as a consequence of the definition of the relation :math:`<` on the rational
   numbers.

.. [#] Here ``ne`` stands for "not equal", ``lt`` stands for "less than", and the ``of`` means that
   we are deducing a ``ne`` statement from a ``lt`` statement. The standard Lean mathematical
   library has many such naming conventions, but you don't need to follow them; you can call your
   own lemmas ``foo`` and ``banana`` if you like.
